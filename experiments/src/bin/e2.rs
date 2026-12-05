//! E2：启发式搜索。对 N ∈ {100,200,500,1000,2000}，用贪心构造 +
//! 模拟退火（目标上界 T 从 2 递增）寻找覆盖 [0,N] 且 max r_A(n) 尽量小的 A。
//! 所有随机数来自 SplitMix64 固定种子；结果均为数值证据，不构成定理。

use et_experiments::{
    append_line, csv_escape, ensure_csv_header, r_counts, Bitset, JsonObj, Rng, DEFAULT_DIR,
    DEFAULT_SEED,
};
use std::time::{Duration, Instant};

struct Heur {
    n: usize,
    target: u32,
    in_a: Vec<bool>,
    pos: Vec<isize>,
    elems: Vec<usize>,
    r: Vec<u32>,
    covered: usize,
    cost: u64,
    w_unc: u64,
}

impl Heur {
    fn new(n: usize, target: u32) -> Self {
        Self {
            n,
            target,
            in_a: vec![false; n + 1],
            pos: vec![-1; n + 1],
            elems: Vec::new(),
            r: vec![0u32; 2 * n + 2],
            covered: 0,
            cost: (n + 1) as u64 * 50,
            w_unc: 50,
        }
    }

    #[inline]
    fn contrib(&self, r: u32) -> u64 {
        if r == 0 {
            self.w_unc
        } else if r > self.target {
            let d = (r - self.target) as u64;
            d * d
        } else {
            0
        }
    }

    #[inline]
    fn bump(&mut self, s: usize, d: i64) {
        let old = self.r[s];
        if s <= self.n {
            self.cost -= self.contrib(old);
            if old > 0 {
                self.covered -= 1;
            }
        }
        let new = if d > 0 { old + 1 } else { old - 1 };
        self.r[s] = new;
        if s <= self.n {
            self.cost += self.contrib(new);
            if new > 0 {
                self.covered += 1;
            }
        }
    }

    fn add_elem(&mut self, x: usize) {
        for i in 0..self.elems.len() {
            let e = self.elems[i];
            self.bump(e + x, 1);
        }
        self.bump(2 * x, 1); // 自配对 (x,x)
        self.pos[x] = self.elems.len() as isize;
        self.elems.push(x);
        self.in_a[x] = true;
    }

    fn remove_elem(&mut self, x: usize) {
        let idx = self.pos[x] as usize;
        let last = *self.elems.last().unwrap();
        self.elems[idx] = last;
        self.pos[last] = idx as isize;
        self.elems.pop();
        self.pos[x] = -1;
        self.in_a[x] = false;
        self.bump(2 * x, -1);
        for i in 0..self.elems.len() {
            let e = self.elems[i];
            self.bump(e + x, -1);
        }
    }

    #[inline]
    fn toggle(&mut self, x: usize) {
        if self.in_a[x] {
            self.remove_elem(x);
        } else {
            self.add_elem(x);
        }
    }

    fn uncovered(&self) -> usize {
        (0..=self.n).filter(|&s| self.r[s] == 0).count()
    }

    fn max_r(&self) -> u32 {
        (0..=self.n).map(|s| self.r[s]).max().unwrap_or(0)
    }

    /// 贪心：每次选取能新覆盖最多当前未覆盖点的元素（0∈A 保证终止）。
    fn greedy(&mut self, rng: &mut Rng) {
        self.add_elem(0);
        self.add_elem(1);
        loop {
            let mut best_a = usize::MAX;
            let mut best_gain = 0i64;
            for a in 0..=self.n {
                if self.in_a[a] {
                    continue;
                }
                let mut gain = 0i64;
                for i in 0..self.elems.len() {
                    let s = a + self.elems[i];
                    if s <= self.n && self.r[s] == 0 {
                        gain += 1;
                    }
                }
                if gain > best_gain || (gain > 0 && gain == best_gain && rng.below(2) == 0) {
                    best_a = a;
                    best_gain = gain;
                }
            }
            if best_a == usize::MAX || best_gain == 0 {
                break;
            }
            self.add_elem(best_a);
        }
    }

    fn set_to(&mut self, target: &[usize]) {
        let cur = self.elems.clone();
        for x in cur {
            self.remove_elem(x);
        }
        for &x in target {
            self.add_elem(x);
        }
    }

    /// 模拟退火，返回过程中最优 cost；结束时状态已恢复为最优解。
    fn anneal(&mut self, rng: &mut Rng, iters: usize, t0: f64, t1: f64) -> u64 {
        let mut best = self.cost;
        let mut best_elems = self.elems.clone();
        for it in 0..iters {
            let temp = t0 * (t1 / t0).powf(it as f64 / iters as f64);
            let x = rng.below(self.n + 1);
            let old = self.cost;
            self.toggle(x);
            let new = self.cost;
            let d = new as i64 - old as i64;
            if d <= 0 || rng.f64() < (-(d as f64) / temp).exp() {
                if new < best {
                    best = new;
                    best_elems = self.elems.clone();
                }
            } else {
                self.toggle(x);
            }
        }
        self.set_to(&best_elems);
        best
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

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let seed = parse_u64(&args, "--seed", DEFAULT_SEED);
    let budget = parse_u64(&args, "--budget-sec", 45);
    let iters_scale = parse_u64(&args, "--iters-scale", 1).max(1);
    let restarts_cli = parse_u64(&args, "--restarts", 2).max(1) as usize;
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

    let mut rng = Rng::new(seed);

    for &n in &[100usize, 200, 500, 1000, 2000] {
        let n_start = Instant::now();
        let cap = Duration::from_secs(budget);
        let iters = ((300_000 + n * 200) as u64 * iters_scale) as usize;
        let restarts = restarts_cli;

        // best_any: (uncovered, max_r, elems)
        let mut best_any: Option<(usize, u32, Vec<usize>)> = None;
        let mut targets: Vec<u32> = Vec::new();
        let mut outcomes: Vec<String> = Vec::new();
        let mut total_iters = 0usize;
        let mut success = false;
        let mut time_out = false;

        for t in 2u32..=12 {
            if n_start.elapsed() >= cap {
                time_out = true;
                break;
            }
            targets.push(t);
            let mut last_unc = usize::MAX;
            let mut last_max = u32::MAX;
            for rep in 0..restarts {
                if n_start.elapsed() >= cap {
                    time_out = true;
                    break;
                }
                let mut h = Heur::new(n, t);
                h.greedy(&mut rng);
                if rep > 0 {
                    for _ in 0..(n / 10) {
                        let x = rng.below(n + 1);
                        h.toggle(x);
                    }
                }
                let _ = h.anneal(&mut rng, iters, 15.0, 0.05);
                total_iters += iters;

                let unc = h.uncovered();
                let mx = h.max_r();
                last_unc = unc;
                last_max = mx;
                let better = match &best_any {
                    None => true,
                    Some(v) => (unc, mx) < (v.0, v.1),
                };
                if better {
                    best_any = Some((unc, mx, h.elems.clone()));
                }
                if unc == 0 && mx <= t {
                    success = true;
                    break;
                }
            }
            outcomes.push(format!(
                "{{\"T\":{},\"uncovered\":{},\"max_r\":{},\"success\":{}}}",
                t, last_unc, last_max, unc_eq_zero_success(last_unc, last_max, t)
            ));
            if success {
                break;
            }
            if time_out {
                break;
            }
        }

        let elapsed = n_start.elapsed().as_secs_f64();
        let (unc, mx, elems) = best_any.clone().unwrap();
        // 用独立实现复核
        let mut a = Bitset::new(n + 1);
        for &x in &elems {
            a.set(x);
        }
        let r = r_counts(&a, n);
        let unc_check = r.iter().filter(|&&v| v == 0).count();
        let mx_check = r.iter().copied().max().unwrap_or(0);
        assert_eq!((unc_check, mx_check), (unc, mx), "增量计数与独立复核不一致 N={}", n);

        let note = if time_out {
            "达到每-N 时间预算；记录的是目前找到的最佳上界（数值证据，非最优性证明）"
        } else if success {
            "在给定 T 下找到完整覆盖且 max r ≤ T 的 A；T 最小性未排除（仅从 T=2 递增搜索）"
        } else {
            "在 T≤12 范围内未找到完整覆盖；记录最佳部分解"
        };

        let mut obj = JsonObj::new();
        obj.s("experiment", "E2_heuristic")
            .u("N", n as u64)
            .u("seed", seed)
            .u("iterations_total", total_iters as u64)
            .u("restarts_per_T", restarts as u64)
            .u("iters_scale", iters_scale)
            .u("budget_sec", budget)
            .f("time_sec", elapsed)
            .u("best_max_r", mx as u64)
            .u("uncovered", unc as u64)
            .u("|A|", elems.len() as u64)
            .arr_u("A", &elems)
            .b("target_reached", success)
            .b("time_out", time_out)
            .s("note", note)
            .raw("targets_tried", &format!("[{}]", targets.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")))
            .raw("per_target", &format!("[{}]", outcomes.join(",")));
        append_line(&jsonl, &obj.build());

        use std::io::Write;
        let mut f = std::fs::OpenOptions::new().append(true).open(&csv).unwrap();
        writeln!(
            f,
            "E2,N{},{},{},best_max_r,{},{},{},{:.4},{}",
            n,
            seed,
            mx,
            elems.len(),
            total_iters,
            unc,
            elapsed,
            csv_escape(note)
        )
        .unwrap();

        println!(
            "E2 N={} max_r={} uncovered={} |A|={} iters={} time={:.3}s success={} timeout={}",
            n, mx, unc, elems.len(), total_iters, elapsed, success, time_out
        );
    }
    println!("结果已追加: {}", jsonl);
    println!("摘要已追加: {}", csv);
}

fn unc_eq_zero_success(unc: usize, mx: u32, t: u32) -> bool {
    unc == 0 && mx <= t
}
