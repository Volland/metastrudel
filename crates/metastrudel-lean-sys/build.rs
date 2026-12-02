//! Builds `libmetastrudel_lean.a` with Lake and links it with the Lean runtime.
//!
//! `METASTRUDEL_LEAN_DIR` overrides the Lean package directory (default
//! `../../lean`). `METASTRUDEL_SKIP_LAKE=1` links an archive built beforehand.

use std::path::PathBuf;
use std::process::Command;

fn main() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let lean_dir = std::env::var("METASTRUDEL_LEAN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| manifest.join("../../lean"));
    let lean_dir = lean_dir.canonicalize().expect("the Lean package directory exists");

    println!("cargo:rerun-if-env-changed=METASTRUDEL_LEAN_DIR");
    println!("cargo:rerun-if-env-changed=METASTRUDEL_SKIP_LAKE");
    for p in ["Metastrudel", "Metastrudel.lean", "ffi", "lakefile.lean", "lake-manifest.json", "lean-toolchain"] {
        println!("cargo:rerun-if-changed={}", lean_dir.join(p).display());
    }

    if std::env::var("METASTRUDEL_SKIP_LAKE").as_deref() != Ok("1") {
        let status = Command::new("lake")
            .args(["build", "metastrudel_lean"])
            .current_dir(&lean_dir)
            .status()
            .expect("`lake` is on PATH (install elan)");
        assert!(status.success(), "`lake build metastrudel_lean` failed");
    }

    let out = Command::new("lean")
        .arg("--print-prefix")
        .current_dir(&lean_dir)
        .output()
        .expect("`lean` is on PATH (install elan)");
    assert!(out.status.success(), "`lean --print-prefix` failed");
    let prefix = PathBuf::from(String::from_utf8(out.stdout).unwrap().trim());

    println!("cargo:rustc-link-search=native={}", lean_dir.join(".lake/build/lib").display());
    println!("cargo:rustc-link-search=native={}", prefix.join("lib/lean").display());
    println!("cargo:rustc-link-search=native={}", prefix.join("lib").display());
    println!("cargo:rustc-link-lib=static=metastrudel_lean");
    for lib in ["Lean", "Std", "Init", "leancpp", "leanrt", "gmp", "uv"] {
        println!("cargo:rustc-link-lib=static={lib}");
    }
    if cfg!(target_os = "macos") {
        println!("cargo:rustc-link-lib=dylib=c++");
    } else {
        println!("cargo:rustc-link-lib=dylib=stdc++");
        println!("cargo:rustc-link-lib=dylib=m");
        println!("cargo:rustc-link-lib=dylib=pthread");
    }
}
