import bank from './bank.js';
export default [
  bank,
  { name: 'A loop to prove', src: `#![targets("x86_64-linux")]

ghost { from native.List use get_elem? as item_at };

/// Keeps the items below a limit.
#[total]
pub fn small(items: &[u32], limit: u32) -> Vec<u32>
    ensures { result ≡ specs.below limit items.now }
{
    let mut kept = Vec::new();
    for &x in items {
        if x < limit {
            kept.push(x);
        }
    }
    kept
}

/// Finds the first place that holds the key.
#[total]
pub fn find(items: &[u32], key: u32) -> Option<usize>
    ensures hit { (i : ℕ) → result ≡ Some i → item_at items.now i ≡ Some key }
    ensures miss { result ≡ None → (i : ℕ) → item_at items.now i ≢ Some key }
{
    let mut i = 0;
    while i < items.len() {
        if items[i] == key {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[total]
pub fn gcd(mut a: u64, mut b: u64) -> u64
    ensures { result ≡ specs.gcd b a }
{
    while b != 0 {
        let rest = a % b;
        a = b;
        b = rest;
    }
    a
}
`, specs: `from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌%◌
from native.Bool use ltb
from std.Bool use cond
from std.List use List, [], ◌∷◌, ◌++◌

abbrev pub below : ℕ → List ℕ → List ℕ
below _ [] = []
below limit (x ∷ rest) = cond (ltb x limit) [ x ] [] ++ below limit rest

-- Euclid's algorithm. AnTT wants to see that it ends, so \`steps\` counts down.
abbrev pub steps : ℕ → ℕ → ℕ → ℕ
steps zero b a = a
steps (suc k) zero a = a
steps (suc k) (suc b) a = steps k (a % suc b) (suc b)

abbrev pub gcd : ℕ → ℕ → ℕ
gcd b a = steps b b a
` },
  { name: 'Weak contracts', src: `#![targets("x86_64-linux")]

/// This contract is true. It is also true of a function that always returns 0.
#[total]
pub fn discount(price: u32, off: u32) -> u32
    ensures { result ≤ price }
{
    price.saturating_sub(off)
}

/// Sorted output is only half of what sorting means.
#[total]
pub fn order(a: u8, b: u8) -> (u8, u8)
    ensures { result.0 ≤ result.1 }
{
    if a < b { (a, b) } else { (b, a) }
}

#[total]
pub fn clamp(x: u8, low: u8, high: u8) -> u8
    requires { low ≤ high }
    ensures { (low ≤ result) × (result ≤ high) }
{
    if x < low {
        low
    } else if x > high {
        high
    } else {
        x
    }
}
`, specs: '' },
  { name: 'Traits and closures', src: `#![targets("x86_64-linux")]

pub trait Priced {
    fn price(&self) -> u16;
}

#[derive(Drop)]
pub struct Ticket { base: u16, seats: u8 }

impl Priced for Ticket {
    fn price(&self) -> u16 {
        self.base / 2 + self.seats as u16
    }
}

/// Charmer tries this with the types that have the trait.
pub fn with_fee<P: Priced>(item: &P) -> u16 {
    item.price() * 2
}

/// And it makes up closures, then shows you the one that breaks the code.
pub fn twice<F: Fn(u8) -> u8>(step: F, start: u8) -> u8
    ensures { result ≤ 200 }
{
    step(step(start))
}
` },
];
