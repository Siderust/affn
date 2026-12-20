use std::{env, path::Path};

fn main() {
    let board = match env::var("TARGET").unwrap().as_str() {
        "thumbv7em-none-eabihf" => "mps2-an386",
        "riscv32imac-unknown-none-elf" => "riscv-virt",
        _ => return,
    };
    let manifest = env::var("CARGO_MANIFEST_DIR").unwrap();
    let memory = Path::new(&manifest)
        .join("boards")
        .join(board)
        .join("memory.x");
    println!("cargo::rerun-if-changed={}", memory.display());
    if board == "mps2-an386" {
        // cortex-m-rt includes memory.x from link.x.
        println!(
            "cargo::rustc-link-search={}",
            memory.parent().unwrap().display()
        );
    } else {
        println!("cargo::rustc-link-arg=-T{}", memory.display());
    }
    println!("cargo::rustc-link-arg=-Tlink.x");
}
