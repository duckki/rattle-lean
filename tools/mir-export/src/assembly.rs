// Local: rustc_middle::mir::InlineAsmOperand and rustc_target::asm in 1.100.1.
// Preserve the resolved register/class and every control edge for model binding.
use super::*;
use rustc_ast::{InlineAsmOptions as Options, InlineAsmTemplatePiece as Piece};
use rustc_target::asm::{InlineAsmArch, InlineAsmRegOrRegClass as Reg};
use syntax::{tag, unwind};

impl<'tcx> Export<'_, 'tcx> {
    fn register(&self, r: Reg) -> Result<Value> {
        let arch = match self
            .tcx
            .sess
            .asm_arch
            .ok_or("unknown assembly architecture")?
        {
            InlineAsmArch::CSKY => json!("CSky"),
            arch => tag(arch),
        };
        Ok(match r {
            Reg::Reg(r) => json!({"Reg":{"arch":arch,"resolvedRegister":r.name().as_ref()}}),
            Reg::RegClass(c) => json!({"RegClass":{"arch":arch,"resolvedClass":c.name().as_str()}}),
        })
    }

    fn asm_operand(&mut self, op: &mir::InlineAsmOperand<'tcx>) -> Result<Value> {
        use mir::InlineAsmOperand::*;
        Ok(match op {
            In { reg, value } => {
                json!({"In":{"register":self.register(*reg)?,"value":self.operand(value)?}})
            }
            Out { reg, late, place } => json!({"Out":{"register":self.register(*reg)?,"late":late,
                "place":place.map(|p|self.place(p)).transpose()?}}),
            InOut {
                reg,
                late,
                in_value,
                out_place,
            } => json!({"InOut":{"register":self.register(*reg)?,"late":late,
                "input":self.operand(in_value)?,"output":out_place.map(|p|self.place(p)).transpose()?}}),
            Const { value } => json!({"Const":{"value":self.const_operand(value)?}}),
            SymFn { value } => json!({"SymFn":{"value":self.const_operand(value)?}}),
            SymStatic { def_id } => json!({"SymStatic":{"definition":open::definition(*def_id)}}),
            Label { target_index } => json!({"Label":{"targetIndex":target_index}}),
        })
    }

    pub fn assembly(&mut self, t: &mir::TerminatorKind<'tcx>) -> Result<Value> {
        let mir::TerminatorKind::InlineAsm {
            asm_macro,
            template,
            operands,
            options,
            line_spans,
            targets,
            unwind: u,
        } = t
        else {
            unreachable!()
        };
        let mut pieces = Vec::new();
        for piece in *template {
            pieces.push(match piece {
                Piece::String(s) => json!({"String":{"text":s}}),
                Piece::Placeholder {
                    operand_idx,
                    modifier,
                    span,
                } => json!({"Placeholder":{
                    "operandIndex":operand_idx,"modifier":modifier,"span":self.span(*span)?}}),
            });
        }
        let ops = operands
            .iter()
            .map(|op| self.asm_operand(op))
            .collect::<Result<Vec<_>>>()?;
        let lines = line_spans
            .iter()
            .map(|s| self.span(*s))
            .collect::<Result<Vec<_>>>()?;
        let targets = targets.iter().map(|b| b.as_u32()).collect::<Vec<_>>();
        Ok(json!({"InlineAsm":{"asm":{
            "asmMacro":tag(asm_macro),"template":pieces,"operands":ops,
            "options":{"pure":options.contains(Options::PURE),"nomem":options.contains(Options::NOMEM),
                "readonly":options.contains(Options::READONLY),"preservesFlags":options.contains(Options::PRESERVES_FLAGS),
                "noReturn":options.contains(Options::NORETURN),"noStack":options.contains(Options::NOSTACK),
                "attSyntax":options.contains(Options::ATT_SYNTAX),"raw":options.contains(Options::RAW),
                "mayUnwind":options.contains(Options::MAY_UNWIND)},
            "lineSpans":lines,"targets":targets,"unwind":unwind(*u)
        }}}))
    }
}
