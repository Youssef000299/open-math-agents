import Mathlib

/-!
# Closed form expression for A099398

Source: https://mathoverflow.net/questions/470850
Credit: @Youssef000299

The source considers, for n ≥ 1, with λ = 1 and k = 2,

  F(n) = λ (2n)! / (n! (n+1)! (k n - 1) (2^n - ∑_{p=0}^{n+1} ⌊(n+1)! / (2 p! (n+1-p)!)⌋)),

computed in ℚ, and reports that F(n) agrees with A099398(n-1) except that at certain
positions there is a division by 3, positions that seem to be described by A356447.
It asks for an adjustment of the expression that removes this issue.

* A099398(m) is the numerator, in lowest terms, of Catalan(m) / ((m+2) 2^(2m-1))
  (OEIS A099398, offset 0). Below it is written 2 Catalan(m) / ((m+2) 4^m), which is the
  same rational and needs no negative power of 2 at m = 0.
* A356447 is the set of k ≥ 1 such that (k+1)(2k-1) does not divide binomial(2k, k).

The statement records the adjustment (take the numerator of F(n) in lowest terms) together
with the source's observation on the factor 3: for every n ≥ 1, the reduced numerator of
F(n) is A099398(n-1), and the reduced denominator of F(n) is 3 when n is in A356447 and
1 otherwise.
-/

namespace OMA.S_mo_470850

/-- The expression of the source, with λ = 1 and k = 2, computed in ℚ. -/
noncomputable def F (n : ℕ) : ℚ :=
  ((2 * n).factorial : ℚ) /
    ((n.factorial : ℚ) * ((n + 1).factorial : ℚ) * (2 * (n : ℚ) - 1) *
      ((2 : ℚ) ^ n - ∑ p ∈ Finset.range (n + 2),
        (⌊((n + 1).factorial : ℚ) / (2 * (p.factorial : ℚ) * ((n + 1 - p).factorial : ℚ))⌋ : ℚ)))

/-- A099398(m): numerator of Catalan(m) / ((m+2) 2^(2m-1)) in lowest terms. -/
noncomputable def A099398 (m : ℕ) : ℤ :=
  ((2 * (catalan m : ℚ)) / (((m : ℚ) + 2) * (4 : ℚ) ^ m)).num

/-- Membership in A356447: (k+1)(2k-1) does not divide binomial(2k, k). -/
def InA356447 (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ (k + 1) * (2 * k - 1) ∣ Nat.centralBinom k

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (F n).num = A099398 (n - 1) ∧
      ((InA356447 n → (F n).den = 3) ∧ (¬ InA356447 n → (F n).den = 1)) := by
  sorry

end OMA.S_mo_470850
