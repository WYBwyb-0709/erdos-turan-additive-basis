//! Erdős–Turán 加法基数值实验：共享核心库（零外部依赖）。
//!
//! 约定：A ⊆ ℕ₀ 用位集表示。
//!   r_A(n) = #{(a,a') : a,a' ∈ A, a ≤ a', a+a' = n}   （无序，允许 a=a'）
//!   R_A(n) = #{(a,a') : a,a' ∈ A,           a+a' = n}   （有序）
//! 恒有 R_A(n) = 2 r_A(n) - 1_{n 偶 且 n/2 ∈ A}，故 2r-1 ≤ R ≤ 2r。

use std::fs::OpenOptions;
use std::io::Write;

pub const DEFAULT_SEED: u64 = 42;
pub const DEFAULT_DIR: &str = "/workspace/REPORT/experiments";

// ---------------------------------------------------------------- 位集

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bitset {
    words: Vec<u64>,
    len: usize,
}

impl Bitset {
    pub fn new(len: usize) -> Self {
        Self {
            words: vec![0u64; (len + 64) / 64],
            len,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn get(&self, i: usize) -> bool {
        i < self.len && (self.words[i >> 6] & (1u64 << (i & 63))) != 0
    }

    /// 返回置位前的值。
    #[inline]
    pub fn set(&mut self, i: usize) -> bool {
        assert!(i < self.len, "index out of bounds");
        let w = i >> 6;
        let mask = 1u64 << (i & 63);
        let old = (self.words[w] & mask) != 0;
        self.words[w] |= mask;
        old
    }

    #[inline]
    pub fn clear(&mut self, i: usize) {
        assert!(i < self.len, "index out of bounds");
        self.words[i >> 6] &= !(1u64 << (i & 63));
    }

    /// 翻转并返回翻转后的值。
    #[inline]
    pub fn toggle(&mut self, i: usize) -> bool {
        assert!(i < self.len, "index out of bounds");
        let w = i >> 6;
        let mask = 1u64 << (i & 63);
        self.words[w] ^= mask;
        (self.words[w] & mask) != 0
    }

    /// 升序枚举所有属于集合的元素。
    pub fn elements(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for (wi, &word) in self.words.iter().enumerate() {
            let mut x = word;
            while x != 0 {
                let bit = x.trailing_zeros() as usize;
                let idx = wi * 64 + bit;
                if idx < self.len {
                    out.push(idx);
                }
                x &= x - 1;
            }
        }
        out
    }
}

// ------------------------------------------------------------ 表示函数

/// 无序表示数 r_A(n)，n = 0..=max_n。
/// 对每个 a ∈ A 只与 b ∈ A, b ≥ a 配对，因此 a=a' 计 1 次，a<b 计 1 次。
pub fn r_counts(a: &Bitset, max_n: usize) -> Vec<u32> {
    let elems = a.elements();
    let mut r = vec![0u32; max_n + 1];
    for i in 0..elems.len() {
        let x = elems[i];
        for &y in &elems[i..] {
            let s = x + y;
            if s <= max_n {
                r[s] += 1;
            }
        }
    }
    r
}

/// 有序表示数 R_A(n)，n = 0..=max_n。
pub fn r_counts_ordered(a: &Bitset, max_n: usize) -> Vec<u32> {
    let elems = a.elements();
    let mut r = vec![0u32; max_n + 1];
    for &x in &elems {
        for &y in &elems {
            let s = x + y;
            if s <= max_n {
                r[s] += 1;
            }
        }
    }
    r
}

// ------------------------------------------------------------ 确定性 RNG

/// SplitMix64：固定种子、跨平台可复现。
pub struct Rng {
    state: u64,
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % (n as u64)) as usize
    }

    #[inline]
    pub fn f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

// ------------------------------------------------------------ JSON 辅助

pub fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

pub struct JsonObj {
    parts: Vec<String>,
}

impl JsonObj {
    pub fn new() -> Self {
        Self { parts: Vec::new() }
    }

    fn push(&mut self, k: &str, v: String) {
        self.parts.push(format!("\"{}\":{}", json_escape(k), v));
    }

    pub fn s(&mut self, k: &str, v: &str) -> &mut Self {
        self.push(k, format!("\"{}\"", json_escape(v)));
        self
    }

    pub fn u(&mut self, k: &str, v: u64) -> &mut Self {
        self.push(k, v.to_string());
        self
    }

    pub fn i(&mut self, k: &str, v: i64) -> &mut Self {
        self.push(k, v.to_string());
        self
    }

    pub fn f(&mut self, k: &str, v: f64) -> &mut Self {
        if v.is_finite() {
            self.push(k, format!("{}", v));
        } else {
            self.push(k, "null".to_string());
        }
        self
    }

    pub fn b(&mut self, k: &str, v: bool) -> &mut Self {
        self.push(k, v.to_string());
        self
    }

    pub fn arr_u(&mut self, k: &str, v: &[usize]) -> &mut Self {
        let inner = v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        self.push(k, format!("[{}]", inner));
        self
    }

    /// 插入已经序列化好的 JSON 片段（调用方保证合法）。
    pub fn raw(&mut self, k: &str, json_value: &str) -> &mut Self {
        self.push(k, json_value.to_string());
        self
    }

    pub fn parts_push_raw(&mut self, k: &str, json_value: &str) -> &mut Self {
        self.raw(k, json_value)
    }

    pub fn build(self) -> String {
        format!("{{{}}}", self.parts.join(","))
    }
}

pub fn append_line(path: &str, line: &str) {
    let mut f = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap_or_else(|e| panic!("无法打开 {}: {}", path, e));
    writeln!(f, "{}", line).unwrap();
}

pub fn ensure_csv_header(path: &str, header: &str) {
    let need = match std::fs::metadata(path) {
        Ok(m) => m.len() == 0,
        Err(_) => true,
    };
    if need {
        let mut f = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .unwrap();
        writeln!(f, "{}", header).unwrap();
    }
}

pub fn csv_escape(s: &str) -> String {
    if s.contains(',') || s.contains('"') || s.contains('\n') {
        format!("\"{}\"", s.replace('"', "\"\""))
    } else {
        s.to_string()
    }
}

// ------------------------------------------------------------ 单元测试

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unordered_example_all_ones() {
        let mut a = Bitset::new(16);
        for &x in &[0usize, 1, 3, 5] {
            a.set(x);
        }
        let r = r_counts(&a, 5);
        assert_eq!(&r[0..6], &[1, 1, 1, 1, 1, 1], "A={{0,1,3,5}} 应覆盖 0..5 且各为 1");
    }

    #[test]
    fn unordered_diagonal_counted() {
        let mut a = Bitset::new(16);
        for &x in &[0usize, 1, 2] {
            a.set(x);
        }
        let r = r_counts(&a, 4);
        assert_eq!(r[2], 2, "2=0+2 与 1+1，无序计数应为 2");
        assert_eq!(r[1], 1, "1=0+1");
        assert_eq!(r[4], 1, "4=2+2");
        assert_eq!(r[3], 1, "3=1+2");
    }

    #[test]
    fn ordered_relation_holds() {
        let sets: [[usize; 5]; 3] = [
            [0, 1, 3, 5, 0],
            [0, 2, 3, 7, 11],
            [1, 4, 6, 9, 13],
        ];
        for s in sets {
            let mut a = Bitset::new(64);
            for &x in &s {
                a.set(x);
            }
            let r = r_counts(&a, 40);
            let big_r = r_counts_ordered(&a, 40);
            for n in 0..=40 {
                let lo = 2u32.saturating_mul(r[n]).saturating_sub(1);
                assert!(big_r[n] >= lo && big_r[n] <= 2 * r[n]);
                let diag = if n % 2 == 0 && a.get(n / 2) { 1 } else { 0 };
                assert_eq!(big_r[n], 2 * r[n] - diag);
            }
        }
    }

    #[test]
    fn rng_is_reproducible() {
        let mut x = Rng::new(42);
        let mut y = Rng::new(42);
        for _ in 0..100 {
            assert_eq!(x.next_u64(), y.next_u64());
        }
    }
}
