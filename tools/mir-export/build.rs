// Local: Link rustc_private against the same compiler that builds the exporter.
use std::process::Command;

fn rustc(flag: &str) -> String {
    let output = Command::new(std::env::var_os("RUSTC").unwrap())
        .arg(flag)
        .output()
        .unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

fn main() {
    let version = rustc("-vV");
    let field = |name| version.lines().find_map(|s| s.strip_prefix(name)).unwrap();
    let commit = field("commit-hash: ");
    assert_eq!(
        commit, "20ddd01716a87c0fcf06ae4752d85a4abc15bcdf",
        "use 1.100.1 with rustc-dev and llvm-tools"
    );
    let sysroot = rustc("--print=sysroot");
    let host = field("host: ");
    println!("cargo:rustc-env=EXPORT_SYSROOT={sysroot}");
    println!("cargo:rustc-env=EXPORT_COMMIT={commit}");
    println!("cargo:rustc-env=EXPORT_TARGET={host}");
    println!("cargo:rustc-link-search=native={sysroot}/lib");
    if cfg!(unix) {
        for dir in ["lib".to_string(), format!("lib/rustlib/{host}/lib")] {
            println!("cargo:rustc-link-arg=-Wl,-rpath,{sysroot}/{dir}");
        }
    }
}
