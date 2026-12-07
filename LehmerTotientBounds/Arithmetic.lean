/-!
# Arithmetic for the prime-factor bounds in Lehmer's totient problem

For a list `l` of primes, `num l = ∏ p` and `den l = ∏ (p - 1)`, so that
`∏ p/(p-1) = num l / den l`. The statements below are the exact arithmetic
used in the reductions of the paper: the products over the first primes of
the relevant lists, the size of the totient once those primes are present,
the margins `10⁻⁶` that absorb the term `1/φ(n)`, and the congruences
modulo `3`.
-/

namespace LehmerTotientBounds

/-- Product of the entries of a list. -/
def num : List Nat → Nat
  | [] => 1
  | p :: l => p * num l

/-- Product of the entries minus one. -/
def den : List Nat → Nat
  | [] => 1
  | p :: l => (p - 1) * den l

/-- The six smallest primes from `5` on have `∏ p/(p-1) = 1.949… < 2`. -/
theorem six_primes_below_two : num [5, 7, 11, 13, 17, 19] < 2 * den [5, 7, 11, 13, 17, 19] := by
  decide

/-- Seven primes from `5` on give `φ ≥ 4·6·10·12·16·18·22 > 10⁶`. -/
theorem seven_primes_totient : den [5, 7, 11, 13, 17, 19, 23] > 10 ^ 6 := by decide

/-- The five smallest primes `≡ 2 (mod 3)` from `5` on have `∏ p/(p-1) = 1.5818… < 3`. -/
theorem five_primes_mod3_below_three : num [5, 11, 17, 23, 29] < 3 * den [5, 11, 17, 23, 29] := by
  decide

/-- `3` and six primes `≡ 2 (mod 3)` give `φ ≥ 2·4·10·16·22·28·40 > 10⁶`. -/
theorem seven_primes_mod3_totient : den [3, 5, 11, 17, 23, 29, 41] > 10 ^ 6 := by decide

/-- If `φ ≥ 10⁶` then `3 - 1/φ ≥ 3(1 - 10⁻⁶)` (scaled by `10⁶ φ`). -/
theorem margin_quotient_three (φ : Nat) (h : φ ≥ 10 ^ 6) :
    3 * 10 ^ 6 * φ - 10 ^ 6 ≥ (3 * 10 ^ 6 - 3) * φ := by
  have : (10:Nat) ^ 6 = 1000000 := by decide
  rw [this] at h ⊢; omega

/-- `3 - 1/φ ≥ 2.999999` once `φ ≥ 10⁶`, the target of the first search. -/
theorem margin_first_search (φ : Nat) (h : φ ≥ 10 ^ 6) :
    3 * 10 ^ 6 * φ - 10 ^ 6 ≥ 2999999 * φ := by
  have : (10:Nat) ^ 6 = 1000000 := by decide
  rw [this] at h ⊢; omega

/-- Companion case: with `M ≥ 5` and `φ ≥ 2·10⁵`,
`(2/3)(M - 1/φ) ≥ (10/3)(1 - 10⁻⁶)`, scaled by `3·10⁶ φ`. -/
theorem margin_companion (M φ : Nat) (hM : M ≥ 5) (h : φ ≥ 200000) :
    2 * (10 ^ 6 * M * φ - 10 ^ 6) ≥ 10 * (10 ^ 6 - 1) * φ := by
  have : (10:Nat) ^ 6 = 1000000 := by decide
  rw [this]
  have : 1000000 * M * φ ≥ 5000000 * φ := by
    have := Nat.mul_le_mul_right φ (Nat.mul_le_mul_left 1000000 hM)
    simpa [Nat.mul_assoc] using this
  omega

/-- If every entry is `≡ 2 (mod 3)` then `∏ (p - 1) ≡ 1 (mod 3)`. -/
theorem den_mod_three (l : List Nat) (h : ∀ p ∈ l, p % 3 = 2) : den l % 3 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp : p % 3 = 2 := h p (List.mem_cons_self ..)
    have hl : den l % 3 = 1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h1 : (p - 1) % 3 = 1 := by omega
    show ((p - 1) * den l) % 3 = 1
    rw [Nat.mul_mod, h1, hl]

/-- With `3 ∣ n`: `φ(n) ≡ 2 (mod 3)` and `n - 1 = M φ(n)` force `M ≡ 1 (mod 3)`. -/
theorem quotient_mod_three_lehmer (n M φ : Nat) (hn : n % 3 = 0) (hφ : φ % 3 = 2)
    (hpos : n ≥ 1) (h : n - 1 = M * φ) : M % 3 = 1 := by
  have h2 : (M * φ) % 3 = 2 := by rw [← h]; omega
  rw [Nat.mul_mod, hφ] at h2
  have : M % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize M % 3 = r at h2 this
  match r, this with
  | 0, _ => simp at h2
  | 1, _ => rfl
  | 2, _ => simp at h2

/-- With `3 ∣ n`: `φ(n) ≡ 2 (mod 3)` and `n + 1 = M φ(n)` force `M ≡ 2 (mod 3)`. -/
theorem quotient_mod_three_companion (n M φ : Nat) (hn : n % 3 = 0) (hφ : φ % 3 = 2)
    (h : n + 1 = M * φ) : M % 3 = 2 := by
  have h2 : (M * φ) % 3 = 1 := by rw [← h]; omega
  rw [Nat.mul_mod, hφ] at h2
  have : M % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize M % 3 = r at h2 this
  match r, this with
  | 0, _ => simp at h2
  | 1, _ => simp at h2
  | 2, _ => rfl

/-- `M ≡ 1 (mod 3)` and `M ≥ 2` give `M ≥ 4`; `M ≡ 2 (mod 3)` and `M ≥ 3` give `M ≥ 5`. -/
theorem quotient_lower (M : Nat) :
    (M % 3 = 1 → M ≥ 2 → M ≥ 4) ∧ (M % 3 = 2 → M ≥ 3 → M ≥ 5) := by
  constructor <;> intros <;> omega

/-- Lemma for the prime `3`: the product of `p/(p-1)` over the other prime factors is
`(2/3) n/φ(n)`, so `n/φ(n) > 4` gives a product above `8/3`. In scaled form:
`3 a > 4·(3/2)·… ` reduces to `2·(4 b + 1) > 8 b` for `a/b = M + 1/φ` with `M = 4`. -/
theorem two_thirds_of_four (B : Nat) : 2 * (4 * B + 1) > 8 * B := by omega

end LehmerTotientBounds
