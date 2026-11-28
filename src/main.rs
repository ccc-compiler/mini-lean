use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        eprintln!("usage: mini-lean <file.lean>");
        return ExitCode::from(2);
    }

    let path = &args[0];
    match mini_lean::run_file(path) {
        Ok(lines) => {
            for line in lines {
                println!("{}", line);
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{}:{}:{}: error: {}", path, e.line, e.col, e.msg);
            ExitCode::from(1)
        }
    }
}
