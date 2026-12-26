//! Builds `libmetastrudel_lean.a` with Lake and links it with the Lean runtime.
//!
//! `METASTRUDEL_LEAN_DIR` overrides the Lean package directory. The default is
//! `../../lean` in the repository; the published crate carries the Lean sources in
//! `lean/`, and builds a copy of them in `OUT_DIR`, since a build may not write to
//! the crate's own directory. Lake then fetches lean-elpi from GitHub.
//! `METASTRUDEL_SKIP_LAKE=1` links an archive built beforehand.

use std::path::{Path, PathBuf};
use std::process::Command;

/// Copy the packaged Lean sources, leaving files that did not change alone.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).expect("the packaged Lean sources").flatten() {
        let (src, dst) = (e.path(), to.join(e.file_name()));
        if src.is_dir() {
            copy_dir(&src, &dst);
        } else {
            let new = std::fs::read(&src).unwrap();
            if std::fs::read(&dst).ok().as_ref() != Some(&new) {
                std::fs::write(&dst, new).unwrap();
            }
        }
    }
}

fn main() {
    // docs.rs has neither Lean nor network, and documentation needs no library.
    if std::env::var_os("DOCS_RS").is_some() {
        return;
    }
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let lean_dir = std::env::var("METASTRUDEL_LEAN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            let repo = manifest.join("../../lean");
            if repo.join("lakefile.lean").exists() {
                return repo;
            }
            let copy = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("lean");
            copy_dir(&manifest.join("lean"), &copy);
            // read by the `#guard` tests of the Lean library, at `../testvectors` as here
            copy_dir(&manifest.join("testvectors"), &copy.with_file_name("testvectors"));
            copy
        });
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
        // Lean's runtime for Linux is built with LLVM's C++ library, which the toolchain
        // carries; GNU's libstdc++ lacks its symbols (`leanc --print-ldflags`).
        println!("cargo:rustc-link-lib=static=c++");
        println!("cargo:rustc-link-lib=static=c++abi");
        println!("cargo:rustc-link-lib=dylib=m");
        println!("cargo:rustc-link-lib=dylib=pthread");
        println!("cargo:rustc-link-lib=dylib=dl");
    }
}
