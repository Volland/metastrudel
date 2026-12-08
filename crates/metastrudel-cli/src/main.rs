fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match metastrudel_cli::run(&args) {
        Ok(out) => println!("{out}"),
        Err(e) => {
            eprintln!("{}", e.message);
            std::process::exit(e.code)
        }
    }
}
