import LehmerTotientBounds.Arithmetic

/-!
# The stamp of the remaining case

The remaining case of Lehmer's problem is `n - 1 = 2φ(n)`. For a product `n` of distinct primes,
`φ(n) = den l` and `n = num l`, so the balance is `n - 2φ(n) = num l - 2 * den l`. The least positive
value of the balance over the products of at most fourteen independent primes from `5` on is
`194372601947`, attained at the product `n_*` of eleven primes below. The statements here check the
arithmetic of that minimiser: its value, its totient, its balance, that its primes are prime and form
an independent set, and how the products of `p/(p-1)` cross `2`; and the companion value `13` at `35`.
-/

namespace LehmerTotientBounds

/-- The eleven primes of the minimiser `n_*`. -/
def nstarPrimes : List Nat := [5, 7, 13, 17, 19, 23, 37, 59, 67, 83, 199]

/-- Trial-division primality test. -/
def primeCheck (n : Nat) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

/-- No prime of the list divides another minus one. -/
def independentCheck (l : List Nat) : Bool :=
  l.all (fun p => l.all (fun q => (q - 1) % p != 0))

/-- `n_* = 5·7·13·17·19·23·37·59·67·83·199 = 8165851206682715`. -/
theorem nstar_value : num nstarPrimes = 8165851206682715 := by decide

/-- `φ(n_*) = 4·6·12·16·18·22·36·58·66·82·198 = 4082828417040384`. -/
theorem nstar_totient : den nstarPrimes = 4082828417040384 := by decide

/-- The balance of `n_*`: `n_* - 2φ(n_*) = 194372601947`. -/
theorem nstar_balance : num nstarPrimes - 2 * den nstarPrimes = 194372601947 := by decide

/-- The balance is positive: `n_*/φ(n_*) > 2`. -/
theorem nstar_above_two : num nstarPrimes > 2 * den nstarPrimes := by decide

/-- The stamp value is odd. -/
theorem stamp_odd : 194372601947 % 2 = 1 := by decide

/-- Every entry of `nstarPrimes` is prime. -/
theorem nstar_primes : nstarPrimes.all primeCheck = true := by decide

/-- The primes of `n_*` form an independent set: none divides another minus one. -/
theorem nstar_independent : independentCheck nstarPrimes = true := by decide

/-- The first nine primes leave `∏ p/(p-1) = 1.96602… < 2`. -/
theorem nine_primes_room :
    num [5, 7, 13, 17, 19, 23, 37, 59, 67] < 2 * den [5, 7, 13, 17, 19, 23, 37, 59, 67] := by decide

/-- The first ten primes leave `∏ p/(p-1) = 1.98999… < 2`; the factor `199/198` carries it past `2`. -/
theorem ten_primes_below_two :
    num [5, 7, 13, 17, 19, 23, 37, 59, 67, 83] < 2 * den [5, 7, 13, 17, 19, 23, 37, 59, 67, 83] := by
  decide

/-- The first nine primes are `494390700895`, the number `A` of the walk. -/
theorem nine_primes_value : num [5, 7, 13, 17, 19, 23, 37, 59, 67] = 494390700895 := by decide

/-- The companion balance at `35`: `2φ(35) - 35 = 13`. -/
theorem companion_thirty_five : 2 * den [5, 7] - num [5, 7] = 13 := by decide

end LehmerTotientBounds
