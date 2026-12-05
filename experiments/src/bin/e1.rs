//! E1：精确搜索。对 M=1,2,3，逐 N 用 DFS+剪枝判定是否存在
//! A ⊆ [0,N] 使 [0,N] ⊆ A+A 且 1 ≤ r_A(n) ≤ M (∀n≤N)。
//!
//! DFS 按 n=0,1,... 递增决定 n 是否属于 A。此时 r[n] 已固定（由所有 <n 的元素贡献），
//! 且加入 n 只会使 r'[n]=r[n]+1（来自 0+n）：
//!   r[n]==0            → 必须加入 n（否则 n 不被覆盖）
//!   r[n]>=M            → 禁止加入 n（加入后 >M）
//!   1<=r[n]<=M-1       → 分支（加入 / 不加入均合法）
//!   r[n]>M             → 该前缀不可行，回溯
//! 若搜索穷尽且无解，则 N 不可行；由单调性得到最大可行 N。
//! 达到节点/时间上限时如实标记 aborted，不声称穷举完成。

use et_experiments::{append_line, csv_escape, ensure_csv_header, r_counts, Bitset, JsonObj, Rng, DEFAULT_DIR, DEFAULT_SEED};
use std::time::{Duration, Instant};

struct Searcher {
    n_max: usize,
    m: u32,
    a: Bitset,
    r: Vec<u32>,
    nodes: u64,
    node_cap: u64,
    start: Instant,
    time_cap: Duration,
    aborted: bool,
    solution: Option<Vec<usize>>,
}

impl Searcher {
    fn new(n_max: usize, m: u32, node_cap: u64, time_cap: Duration) -> Self {
        Self {
            n_max,
            m,
            a: Bitset::new(n_max + 1),
            r: vec![0u32; 2 * n_max + 2],
            nodes: 0,
            node_cap,
            start: Instant::now(),
            time_cap,
            aborted: false,
            solution: None,
        }
    }

    #[inline]
    fn add(&mut self, x: usize) {
        // 本 DFS 中所有已选元素均 < x；保留 e<=x 过滤以保证无序配对唯一。
        for i in 0..self.a.len() {
            if self.a.get(i) && i <= x {
                self.r[x + i] += 1;
            }
        }
        self.r[2 * x] += 1; // 自配对 (x,x)
        self.a.set(x);
    }

    #[inline]
    fn remove(&mut self, x: usize) {
        self.a.clear(x);
        self.r[2 * x] -= 1;
        for i in 0..self.a.len() {
            if self.a.get(i) && i <= x {
                self.r[x + i] -= 1;
            }
        }
    }

    fn dfs(&mut self, k: usize) -> bool {
        if self.aborted {
            return false;
        }
        self.nodes += 1;
        if self.nodes >= self.node_cap
            || (self.nodes & 8191 == 0 && self.start.elapsed() >= self.time_cap)
        {
            self.aborted = true;
            return false;
        }
        if k > self.n_max {
            self.solution = Some(self.a.elements());
            return true;
        }
        let rk = self.r[k];
        if rk > self.m {
            return false;
        }
        if rk == 0 {
            self.add(k);
            if self.dfs(k + 1) {
                return true;
            }
            self.remove(k);
            return false;
        }
        if rk >= self.m {
            return self.dfs(k + 1);
        }
        // 1 <= rk <= M-1：先试“不加入”（更小的集合），再试“加入”。
        if self.dfs(k + 1) {
            return true;
        }
        self.add(k);
        if self.dfs(k + 1) {
            return true;
        }
        self.remove(k);
        false
    }
}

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

fn parse_str(args: &[String], key: &str, default: &str) -> String {
    for (i, a) in args.iter().enumerate() {
        if a == key {
            return args.get(i + 1).unwrap_or_else(|| panic!("{} 缺少参数值", key)).clone();
        }
    }
    default.to_string()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let m = parse_u64(&args, "--M", 1) as u32;
    let seed = parse_u64(&args, "--seed", DEFAULT_SEED);
    let node_cap = parse_u64(&args, "--node-cap", 200_000_000);
    let budget = parse_u64(&args, "--budget-sec", 40);
    let dir = parse_str(&args, "--dir", DEFAULT_DIR);
    let max_n_cap = parse_u64(&args, "--max-N", 400) as usize;

    assert!((1..=3).contains(&m), "--M 只能是 1,2,3");

    let jsonl = format!("{}/results.jsonl", dir);
    let csv = format!("{}/summary.csv", dir);
    ensure_csv_header(
        &csv,
        "experiment,instance,seed,value,metric,aux1,aux2,aux3,time_sec,note",
    );

    let global_start = Instant::now();
    let time_cap = Duration::from_secs(budget);
    let mut rng = Rng::new(seed ^ (m as u64).wrapping_mul(0x9E3779B97F4A7C15));
    // 消耗少量随机数以确定性地打乱搜索中的次要选择（当前 DFS 顺序固定，仅记录种子）。
    let _ = rng.next_u64();

    let mut best_n: Option<usize> = None;
    let mut best_a: Vec<usize> = Vec::new();
    let mut total_nodes: u64 = 0;
    let mut aborted_n: Option<usize> = None;
    let mut trials: Vec<(usize, u64, f64, bool, bool)> = Vec::new(); // N, nodes, sec, feasible, aborted

    for n in 0..=max_n_cap {
        if global_start.elapsed() >= time_cap {
            aborted_n = Some(n);
            break;
        }
        let remaining = time_cap
            .checked_sub(global_start.elapsed())
            .unwrap_or(Duration::ZERO);
        let mut s = Searcher::new(n, m, node_cap, remaining);
        let t0 = Instant::now();
        let found = s.dfs(0);
        let sec = t0.elapsed().as_secs_f64();
        total_nodes += s.nodes;
        trials.push((n, s.nodes, sec, found, s.aborted));

        if found {
            // 用独立实现复核不变量。
            let mut a = Bitset::new(n + 1);
            for &x in &s.solution.clone().unwrap() {
                a.set(x);
            }
            let r = r_counts(&a, n);
            assert!(r.iter().all(|&v| v >= 1 && v <= m), "复核失败: M={} N={}", m, n);
            best_n = Some(n);
            best_a = a.elements();
            if trials.len() > 30 {
                trials.remove(0);
            }
        } else if s.aborted {
            aborted_n = Some(n);
            break;
        } else {
            // 穷尽且无解 → 由单调性，最大可行 N = n-1。
            break;
        }
    }

    let elapsed = global_start.elapsed().as_secs_f64();
    let verified = best_n.is_some() && aborted_n.is_none();
    let note = if aborted_n.is_some() {
        "达到时间/节点预算，未穷举该 N；所列最大值为已验证下界，非最终结论"
    } else {
        "搜索已穷尽到首个不可行 N，最大可行 N 为严格结论（在搜索空间 [0,N] 内）"
    };

    let trial_json = trials
        .iter()
        .map(|&(n, nodes, sec, feasible, aborted)| {
            format!(
                "{{\"N\":{},\"nodes\":{},\"sec\":{:.6},\"feasible\":{},\"aborted\":{}}}",
                n, nodes, sec, feasible, aborted
            )
        })
        .collect::<Vec<_>>()
        .join(",");

    let mut obj = JsonObj::new();
    obj.s("experiment", "E1_exact")
        .u("M", m as u64)
        .u("seed", seed)
        .u("node_cap", node_cap)
        .u("budget_sec", budget)
        .u("max_n_cap", max_n_cap as u64)
        .i("max_feasible_N_verified", best_n.map(|x| x as i64).unwrap_or(-1))
        .b("exhaustively_verified", verified)
        .u("nodes_total", total_nodes)
        .f("time_sec", elapsed)
        .arr_u("witness_A", &best_a)
        .u("witness_size", best_a.len() as u64)
        .i("aborted_at_N", aborted_n.map(|x| x as i64).unwrap_or(-1))
        .s("note", note)
        .parts_push_raw("trials", &format!("[{}]", trial_json));
    append_line(&jsonl, &obj.build());

    use std::io::Write;
    let mut f = std::fs::OpenOptions::new().append(true).open(&csv).unwrap();
    writeln!(
        f,
        "E1,M{},{},{},max_feasible_N,{},{},{},{:.4},{}",
        m,
        seed,
        best_n.map(|x| x.to_string()).unwrap_or_else(|| "NA".into()),
        best_a.len(),
        total_nodes,
        aborted_n.map(|x| x.to_string()).unwrap_or_else(|| "NA".into()),
        elapsed,
        csv_escape(note)
    )
    .unwrap();

    println!(
        "E1 M={} seed={} 最大可行N={:?} A={:?} nodes={} time={:.3}s aborted_at_N={:?}",
        m, seed, best_n, best_a, total_nodes, elapsed, aborted_n
    );
    println!("结果已追加: {}", jsonl);
    println!("摘要已追加: {}", csv);
}
