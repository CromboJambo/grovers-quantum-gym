//! Möbius Oscillation Analysis Binary
//!
//! Runs the M(x) / Q(x) / E(x) oscillation analysis and optionally exports CSV.
//!
//! Usage:
//!   cargo run --bin mobius_oscillation [LIMIT]
//!   cargo run --bin mobius_oscillation 1000000 --csv output.csv

use clap::Parser;
use shor_grover_exploration::riemann::mobius_oscillation::{
    analyze_oscillations, export_csv, scaling_analysis,
};

#[derive(Parser)]
#[command(name = "mobius_oscillation", about = "Möbius oscillation and square-free distribution analysis")]
struct Args {
    /// Upper limit for the analysis (default: 100000)
    #[arg(default_value_t = 100_000)]
    limit: usize,

    /// Export CSV to this path
    #[arg(long)]
    csv: Option<String>,
}

fn main() {
    let args = Args::parse();

    if args.csv.is_some() {
        eprintln!("Exporting CSV for limit {}...", args.limit);
        if let Err(e) = export_csv(args.limit, args.csv.as_ref().unwrap()) {
            eprintln!("Error writing CSV: {}", e);
            std::process::exit(1);
        }
        eprintln!("CSV exported.");
    }

    analyze_oscillations(args.limit);
    
    if args.limit >= 100_000 {
        println!();
        scaling_analysis(args.limit);
    }
}
