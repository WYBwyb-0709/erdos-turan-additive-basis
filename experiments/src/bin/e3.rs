//! E3：不等式数值检验。验证 2*r_A(n)-1 ≤ R_A(n) ≤ 2*r_A(n)，
//! 其中 R 为有序计数。同时进行小规模子集穷举与大规模随机抽样。

use et_experiments::{
    append_line, csv_escape, ensure_csv_header, r_counts, r_counts_ordered, Bitset, JsonObj, Rng,
    DEFAULT_DIR, DEFAULT_SEED,
};
use std::time::Instant;

fn parse_u64(args: &[String], key: &str, default: u64) -> u64 {
    for (i, a) in args.iter().enumerate() {
        if a == key {
            return args
                .get(i + 1)
                .unwrap_or_else(|| panic!("{} 缺少参数值", key))
                .parse()
                .unwrap_or_else(|_| panic!("{} 参数非整数", key));
        }
    }
    default
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seed = parse_u64(&args, "--seed", DEFAULT_SEED);
    let trials = parse_u64(&args, "--trials", 60) as usize;
    let dir = args
        .iter()
        .position(|a| a == "--dir")
        .and_then(|i| args.get(i + 1).cloned())
        .unwrap_or_else(|| DEFAULT_DIR.to_string());

    let jsonl = format!("{}/results.jsonl", dir);
    let csv = format!("{}/summary.csv", dir);
    ensure_csv_header(
        &csv,
        "experiment,instance,seed,value,metric,aux1,aux2,aux3,time_sec,note",
    );

    let start = Instant::now();
    let mut total_checks = 0u64;
    let mut violations = 0u64;
    let mut examples: Vec<String> = Vec::new();

    // (a) 穷举 [0,10] 的全部子集（含空集），检查 n = 0..20。
    let m = 10usize;
    let mut exhaustive_subsets = 0u64;
    for mask in 0u32..(1u32 << (m + 1)) {
        let mut a = Bitset::new(m + 1);
        for i in 0..=m {
            if (mask >> i) & 1 == 1 {
                a.set(i);
            }
        }
        let r = r_counts(&a, 2 * m);
        let big_r = r_counts_ordered(&a, 2 * m);
        for n in 0..=2 * m {
            total_checks += 1;
            let lo = 2u32.saturating_mul(r[n]).saturating_sub(1);
            let diag = if n % 2 == 0 && a.get(n / 2) { 1 } else { 0 };
            let ident_ok = big_r[n] == 2 * r[n] - diag;
            if big_r[n] < lo || big_r[n] > 2 * r[n] || !ident_ok {
                violations += 1;
                if examples.len() < 5 {
                    examples.push(format!("穷举 mask={} n={} r={} R={}", mask, n, r[n], big_r[n]));
                }
            }
        }
        exhaustive_subsets += 1;
    }

    // (b) 随机较大集合：固定种子，密度与规模随 trial 变化。
    let mut rng = Rng::new(seed);
    for trial in 0..trials {
        let n = 60 + trial * 20;
        let density = 0.08 + 0.5 * rng.f64();
        let mut a = Bitset::new(n + 1);
        for i in 0..=n {
            if rng.f64() < density {
                a.set(i);
            }
        }
        let r = r_counts(&a, 2 * n);
        let big_r = r_counts_ordered(&a, 2 * n);
        for s in 0..=2 * n {
            total_checks += 1;
            let lo = 2u32.saturating_mul(r[s]).saturating_sub(1);
            let diag = if s % 2 == 0 && a.get(s / 2) { 1 } else { 0 };
            let ident_ok = big_r[s] == 2 * r[s] - diag;
            if big_r[s] < lo || big_r[s] > 2 * r[s] || !ident_ok {
                violations += 1;
                if examples.len() < 5 {
                    examples.push(format!("随机 trial={} n={} s={} r={} R={}", trial, n, s, r[s], big_r[s]));
                }
            }
        }
    }

    let elapsed = start.elapsed().as_secs_f64();
    let note = if violations == 0 {
        "所有被检查的 (A,n) 均满足不等式且满足 R=2r-1_{n/2∈A}；这是有限检验，不是定理证明"
    } else {
        "发现违例，需检查计数实现"
    };

    let mut obj = JsonObj::new();
    obj.s("experiment", "E3_inequality")
        .u("seed", seed)
        .u("exhaustive_subsets", exhaustive_subsets)
        .u("random_trials", trials as u64)
        .u("total_checks", total_checks)
        .u("violations", violations)
        .f("time_sec", elapsed)
        .s("note", note)
        .raw(
            "examples",
            &format!(
                "[{}]",
                examples
                    .iter()
                    .map(|s| format!("\"{}\"", et_experiments::json_escape(s)))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        );
    append_line(&jsonl, &obj.build());

    use std::io::Write;
    let mut f = std::fs::OpenOptions::new().append(true).open(&csv).unwrap();
    writeln!(
        f,
        "E3,all,{},{},violations,{},{},{},{:.4},{}",
        seed, violations, exhaustive_subsets, total_checks, trials, elapsed, csv_escape(note)
    )
    .unwrap();

    println!(
        "E3 seed={} 穷举子集={} 随机试验={} 检查点数={} 违例={} time={:.3}s",
        seed, exhaustive_subsets, trials, total_checks, violations, elapsed
    );
    println!("结果已追加: {}", jsonl);
    println!("摘要已追加: {}", csv);
    assert_eq!(violations, 0, "不等式检验出现违例");
}
