import OMAStatements.S_oeis_a077653

/-!
# A077653: Cloitre's conjecture holds exactly for primitive initial triples

Youssef BERHAYLA (@Youssef000299), with the assistance of Claude.

Let `z(1)=x, z(2)=y, z(3)=w, z(n) = |z(n-1) - z(n-2) - z(n-3)|` with `x y w : ℕ`, let
`M(n)` be its running maximum and `g = gcd(x, y, w)`. If the sequence is unbounded:
* `restricted`: if `g = 1`, then `M(n) = ⌊√(n + C)⌋` for all large `n`;
* `general`: in every case, `M(n) = g · ⌊√(n + C)⌋` for all large `n`;
* `cloitre_iff`: Cloitre's formula `M(n) = ⌊√(n + C)⌋` eventually holds iff `g = 1`.

Proof idea. For a window `(a, b, c)` put `D = c - a`. The next window has
`D' = |D - b| - b`, so `|D|` never increases, and it strictly decreases when `1 ≤ b < D`.
Hence `|D|` is eventually a constant `δ`.
* `δ = 0` forces period two, contradicting unboundedness.
* `δ > 0`: the windows are frames `(a, b, a + δ)` whose falling strand must hit `0` exactly,
  so `δ` divides every term, hence `δ ∣ gcd(x, y, w) = 1`.
* With `δ = 1` the sequence is a run of explicit blocks `0, m, 1, m-1, …, m, 0` and the
  running maximum is `⌊√(n + C)⌋`.
-/

namespace OMA.A077653Restricted
open OMA.S_oeis_a077653

section
variable (x y w : ℕ)

local notation "S" => seq (x : ℤ) (y : ℤ) (w : ℤ)

theorem rec3 (n : ℕ) (hn : 1 ≤ n) : S (n+3) = |S (n+2) - S (n+1) - S n| := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

theorem nonneg : ∀ n, 0 ≤ S n
  | 0 => le_refl _
  | 1 => by show (0:ℤ) ≤ (x:ℤ); positivity
  | 2 => by show (0:ℤ) ≤ (y:ℤ); positivity
  | 3 => by show (0:ℤ) ≤ (w:ℤ); positivity
  | _+4 => abs_nonneg _

/-- The difference across a window. -/
def D (n : ℕ) : ℤ := S (n+2) - S n

theorem D_step (n : ℕ) (hn : 1 ≤ n) :
    D x y w (n+1) = |D x y w n - S (n+1)| - S (n+1) := by
  have h : S (n+3) = |S (n+2) - S (n+1) - S n| := rec3 x y w n hn
  have e : D x y w (n+1) = S (n+3) - S (n+1) := rfl
  rw [e, h, show S (n+2) - S (n+1) - S n = D x y w n - S (n+1) by unfold D; ring]

/-- A frame `(a, b, a + d)` at position `n`. -/
def Fr (d : ℤ) (n : ℕ) (a b : ℤ) : Prop :=
  S n = a ∧ S (n+1) = b ∧ S (n+2) = a + d

theorem transfer (d : ℤ) (hd : 0 ≤ d) (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) (hb : 0 ≤ b)
    (h : Fr x y w d n a (b + d)) : Fr x y w d (n+2) (a + d) b := by
  obtain ⟨h0, h1, h2⟩ := h
  have ha : 0 ≤ a := h0 ▸ nonneg x y w n
  have h3 : S (n+3) = b := by
    rw [rec3 x y w n hn, h0, h1, h2, show a + d - (b + d) - a = -b by ring, abs_neg,
      abs_of_nonneg hb]
  have r4 : S (n+4) = |S (n+3) - S (n+2) - S (n+1)| := rec3 x y w (n+1) (by omega)
  have h4 : S (n+4) = a + d + d := by
    rw [r4, h3, h2, h1, show b - (a + d) - (b + d) = -(a + d + d) by ring, abs_neg,
      abs_of_nonneg (by linarith)]
  exact ⟨h2, h3, h4⟩

theorem reset (d : ℤ) (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) (a : ℤ)
    (h : Fr x y w d n a 0) : Fr x y w d (n+1) 0 (a + d) := by
  obtain ⟨h0, h1, h2⟩ := h
  have h3 : S (n+3) = d := by
    rw [rec3 x y w n hn, h0, h1, h2, show a + d - 0 - a = d by ring, abs_of_pos hd]
  refine ⟨h1, h2, ?_⟩
  show S (n+3) = 0 + d
  rw [h3, zero_add]

theorem drain (d : ℤ) (hd : 0 ≤ d) : ∀ (k n : ℕ), 1 ≤ n → ∀ a : ℤ,
    Fr x y w d n a ((k : ℤ) * d) → Fr x y w d (n + 2*k) (a + (k : ℤ) * d) 0
  | 0, n, _, a, h => by simpa using h
  | k+1, n, hn, a, h => by
    have h' := transfer x y w d hd n hn a ((k : ℤ) * d) (mul_nonneg (by positivity) hd) (by
      have e : ((k+1 : ℕ) : ℤ) * d = (k : ℤ) * d + d := by push_cast; ring
      rwa [e] at h)
    have := drain d hd k (n+2) (by omega) (a + d) h'
    rw [show n + 2 + 2*k = n + 2*(k+1) by ring,
      show a + d + (k : ℤ) * d = a + ((k+1 : ℕ) : ℤ) * d by push_cast; ring] at this
    exact this

/-! ## The potential `|D|` -/

theorem abs_step_le (d b : ℤ) (hb : 0 ≤ b) : |(|d - b| - b)| ≤ |d| := by
  rcases le_total d b with h | h
  · rw [abs_of_nonpos (by linarith : d - b ≤ 0), show -(d - b) - b = -d by ring, abs_neg]
  · rw [abs_of_nonneg (by linarith : 0 ≤ d - b), abs_of_nonneg (by linarith : 0 ≤ d), abs_le]
    constructor <;> linarith

theorem abs_step_lt (d b : ℤ) (hb : 1 ≤ b) (hbd : b < d) : |(|d - b| - b)| < |d| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ d - b), abs_of_pos (by linarith : 0 < d), abs_lt]
  constructor <;> linarith

theorem natAbs_anti (n : ℕ) :
    (D x y w (n+2)).natAbs ≤ (D x y w (n+1)).natAbs := by
  have h : D x y w (n+2) = |D x y w (n+1) - S (n+2)| - S (n+2) :=
    D_step x y w (n+1) (by omega)
  have hle := abs_step_le (D x y w (n+1)) (S (n+2)) (nonneg x y w _)
  rw [← h, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hle
  exact_mod_cast hle

theorem stabilize (F : ℕ → ℕ) (hF : ∀ n, F (n+1) ≤ F n) :
    ∃ n0 δ, ∀ n, n0 ≤ n → F n = δ := by
  classical
  have hex : ∃ k, ∃ n, F n = k := ⟨F 0, 0, rfl⟩
  obtain ⟨n0, hn0⟩ := Nat.find_spec hex
  refine ⟨n0, Nat.find hex, fun n hn => le_antisymm ?_ ?_⟩
  · rw [← hn0]; exact (antitone_nat_of_succ_le hF) hn
  · exact Nat.find_min' hex ⟨n, rfl⟩

/-! ## Stable phase -/

section stable
variable (δ : ℕ) (m0 : ℕ) (hm0 : 1 ≤ m0)
  (hst : ∀ n, m0 ≤ n → (D x y w n).natAbs = δ)
include hm0 hst

theorem nodec (n : ℕ) (hn : m0 ≤ n) (hD : D x y w n = δ) :
    S (n+1) = 0 ∨ (δ : ℤ) ≤ S (n+1) := by
  by_contra hc
  push Not at hc
  have hb := nonneg x y w (n+1)
  have h1 : 1 ≤ S (n+1) := by omega
  have hlt := abs_step_lt (D x y w n) (S (n+1)) h1 (by rw [hD]; exact hc.2)
  rw [← D_step x y w n (by omega), Int.abs_eq_natAbs, Int.abs_eq_natAbs,
    hst (n+1) (by omega), hst n hn] at hlt
  exact lt_irrefl _ hlt

theorem dvd_mid (hδ : 0 < δ) : ∀ (k : ℕ) (n : ℕ) (a b : ℤ), b.toNat = k → m0 ≤ n →
    Fr x y w δ n a b → (δ : ℤ) ∣ b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n a b hk hn h
    have hb : 0 ≤ b := h.2.1 ▸ nonneg x y w (n+1)
    have hD : D x y w n = δ := by
      unfold D; rw [h.2.2, h.1]; ring
    rcases nodec x y w δ m0 hm0 hst n hn hD with h0 | hge
    · rw [← h.2.1, h0]; exact dvd_zero _
    · have hge' : (δ : ℤ) ≤ b := h.2.1 ▸ hge
      have h' := transfer x y w δ (by positivity) n (by omega) a (b - δ) (by linarith)
        (by rw [sub_add_cancel]; exact h)
      have hlt : (b - δ).toNat < k := by
        rw [← hk]; have : (0:ℤ) < δ := by exact_mod_cast hδ
        omega
      have := ih _ hlt (n+2) (a + δ) (b - δ) rfl (by omega) h'
      have := dvd_add this (dvd_refl (δ : ℤ))
      rwa [sub_add_cancel] at this

/-- In the stable phase, `δ` divides all three terms of some window at or after `m0`. -/
theorem dvd_window (hδ : 0 < δ) : ∃ n, m0 ≤ n ∧
    (δ : ℤ) ∣ S n ∧ (δ : ℤ) ∣ S (n+1) ∧ (δ : ℤ) ∣ S (n+2) := by
  have hd : (0 : ℤ) < δ := by exact_mod_cast hδ
  -- a window with `D = +δ`
  obtain ⟨n1, hn1, hD1⟩ : ∃ n1, m0 ≤ n1 ∧ D x y w n1 = δ := by
    rcases Int.natAbs_eq (D x y w m0) with h | h
    · exact ⟨m0, le_rfl, by rw [h, hst m0 le_rfl]⟩
    · refine ⟨m0 + 1, by omega, ?_⟩
      rw [D_step x y w m0 hm0, h, hst m0 le_rfl]
      have hb := nonneg x y w (m0+1)
      rw [abs_of_nonpos (by linarith)]
      ring
  have hF : Fr x y w δ n1 (S n1) (S (n1+1)) :=
    ⟨rfl, rfl, by have := hD1; unfold D at this; linarith⟩
  have hb := dvd_mid x y w δ m0 hm0 hst hδ _ n1 _ _ rfl hn1 hF
  obtain ⟨c, hc⟩ := hb
  have hc0 : 0 ≤ c := by
    have := nonneg x y w (n1+1)
    rw [hc] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hd
  have hF' : Fr x y w δ n1 (S n1) ((c.toNat : ℤ) * δ) := by
    rw [Int.toNat_of_nonneg hc0, mul_comm, ← hc]; exact hF
  have hdr := drain x y w δ hd.le c.toNat n1 (by omega) _ hF'
  have hre := reset x y w δ hd _ (by omega) _ hdr
  have hmid := dvd_mid x y w δ m0 hm0 hst hδ _ _ _ _ rfl (by omega) hre
  have ha : (δ : ℤ) ∣ S n1 := by
    have h2 : (δ : ℤ) ∣ (c.toNat : ℤ) * δ + δ := dvd_add (dvd_mul_left _ _) (dvd_refl _)
    have := (dvd_add_left h2).mp (by rwa [add_assoc] at hmid)
    exact this
  refine ⟨n1, hn1, ha, ⟨c, hc⟩, ?_⟩
  rw [hF.2.2]
  exact dvd_add ha (dvd_refl _)

end stable

/-- Divisibility of a window propagates backwards to the initial values. -/
theorem dvd_back (d : ℤ) : ∀ j n, 1 ≤ n →
    d ∣ S (n + j) → d ∣ S (n + j + 1) → d ∣ S (n + j + 2) → d ∣ S n ∧ d ∣ S (n+1) ∧ d ∣ S (n+2)
  | 0, n, _, h0, h1, h2 => ⟨h0, h1, h2⟩
  | j+1, n, hn, h0, h1, h2 => by
    have r : S (n + j + 3) = |S (n + j + 2) - S (n + j + 1) - S (n + j)| :=
      rec3 x y w (n + j) (by omega)
    have h3 : d ∣ S (n + j + 3) := h2
    rw [r] at h3
    have h4 := (dvd_abs _ _).mp h3
    have hj : d ∣ S (n + j) := by
      have := dvd_sub (dvd_sub (show d ∣ S (n + j + 2) from h1) (show d ∣ S (n + j + 1) from h0)) h4
      rwa [show S (n + j + 2) - S (n + j + 1) - (S (n + j + 2) - S (n + j + 1) - S (n + j))
        = S (n + j) by ring] at this
    exact dvd_back d j n hn hj h0 h1

/-! ## The block structure when `δ = 1` -/

theorem walk (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (h : Fr x y w 1 n 0 m) :
    ∀ t, t ≤ m → Fr x y w 1 (n + 2*t) t ((m : ℤ) - t)
  | 0, _ => by simpa using h
  | t+1, ht => by
    have ih := walk n hn m h t (by omega)
    have h' := transfer x y w 1 (by norm_num) (n + 2*t) (by omega) t ((m : ℤ) - t - 1)
      (by omega) (by rwa [sub_add_cancel])
    rw [show n + 2*t + 2 = n + 2*(t+1) by ring] at h'
    push_cast
    rwa [show ((m : ℤ) - (t + 1)) = (m : ℤ) - t - 1 by ring]

theorem next_block (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (h : Fr x y w 1 n 0 m) :
    Fr x y w 1 (n + 2*m + 1) 0 (m+1) := by
  have h1 := walk x y w n hn m h m le_rfl
  rw [sub_self] at h1
  have := reset x y w 1 (by norm_num) _ (by omega) _ h1
  simpa using this

/-! ## Running maximum -/

theorem le_maxUpTo : ∀ n k, 1 ≤ k → k ≤ n → S k ≤ maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) n
  | 0, k, h1, h2 => by omega
  | n+1, k, h1, h2 => by
    show S k ≤ max (maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) n) (S (n+1))
    rcases Nat.lt_or_ge k (n+1) with h | h
    · exact le_max_of_le_left (le_maxUpTo n k h1 (by omega))
    · obtain rfl : k = n+1 := by omega
      exact le_max_right _ _

theorem maxUpTo_le (B : ℤ) (hB : 0 ≤ B) : ∀ n, (∀ k, 1 ≤ k → k ≤ n → S k ≤ B) →
    maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) n ≤ B
  | 0, _ => by show (0:ℤ) ≤ B; exact hB
  | n+1, h => by
    show max (maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) n) (S (n+1)) ≤ B
    exact max_le (maxUpTo_le B hB n (fun k h1 h2 => h k h1 (by omega))) (h (n+1) (by omega) le_rfl)

/-- **Cloitre's conjecture for primitive triples.**
Author: Youssef BERHAYLA (@Youssef000299), with the assistance of Claude. -/
theorem restricted (hg : Nat.gcd (Nat.gcd x y) w = 1)
    (hunb : ∀ B : ℤ, ∃ n : ℕ, 1 ≤ n ∧ B < seq x y w n) :
    ∃ N : ℕ, ∃ C : ℤ, ∀ n : ℕ, N < n →
      maxUpTo x y w n = Int.floor (Real.sqrt ((n : ℝ) + (C : ℝ))) := by
  obtain ⟨n0, δ, hst0⟩ := stabilize (fun n => (D x y w (n+1)).natAbs) (natAbs_anti x y w)
  have hst : ∀ n, n0 + 1 ≤ n → (D x y w n).natAbs = δ := by
    intro n hn
    have := hst0 (n - 1) (by omega)
    simpa [show n - 1 + 1 = n by omega] using this
  -- `δ = 0` is impossible
  rcases Nat.eq_zero_or_pos δ with hδ0 | hδ
  · exfalso
    set B := ∑ k ∈ Finset.range (n0 + 3), S k
    have hB : ∀ m, S m ≤ B := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases hm : m < n0 + 3
        · exact Finset.single_le_sum (fun k _ => nonneg x y w k) (Finset.mem_range.mpr hm)
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          have h := hst m' (by omega)
          rw [hδ0, Int.natAbs_eq_zero] at h
          unfold D at h
          have := ih m' (by omega)
          linarith
    obtain ⟨n, _, hn⟩ := hunb B
    exact absurd (hB n) (not_le.mpr hn)
  -- `δ ∣ gcd = 1`
  obtain ⟨n1, hn1, d0, d1, d2⟩ := dvd_window x y w δ (n0+1) (by omega) hst hδ
  obtain ⟨dx, dy, dw⟩ := dvd_back x y w (δ : ℤ) (n1 - 1) 1 le_rfl
    (by rwa [show 1 + (n1 - 1) = n1 by omega])
    (by rwa [show 1 + (n1 - 1) + 1 = n1 + 1 by omega])
    (by rwa [show 1 + (n1 - 1) + 2 = n1 + 2 by omega])
  have hdx : δ ∣ x := Int.natCast_dvd_natCast.mp dx
  have hdy : δ ∣ y := Int.natCast_dvd_natCast.mp dy
  have hdw : δ ∣ w := Int.natCast_dvd_natCast.mp dw
  have h1 : δ = 1 := Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd hdx hdy) hdw)
  subst h1
  -- reach a frame `(0, K, 1)`
  obtain ⟨p, K, hp, hK⟩ : ∃ p K : ℕ, 1 ≤ p ∧ Fr x y w 1 p 0 K := by
    obtain ⟨n2, hn2, hD2⟩ : ∃ n2, n0 + 1 ≤ n2 ∧ D x y w n2 = 1 := by
      rcases Int.natAbs_eq (D x y w (n0+1)) with h | h
      · exact ⟨n0+1, le_rfl, by rw [h, hst (n0+1) le_rfl]; rfl⟩
      · refine ⟨n0 + 2, by omega, ?_⟩
        have := D_step x y w (n0+1) (by omega)
        rw [h, hst (n0+1) le_rfl] at this
        have hb := nonneg x y w (n0+1+1)
        rw [this, abs_of_nonpos (by push_cast; linarith)]
        push_cast; ring
    have ha := nonneg x y w n2
    have hb := nonneg x y w (n2+1)
    have hF : Fr x y w 1 n2 ((S n2).toNat : ℤ) (((S (n2+1)).toNat : ℤ) * 1) := by
      rw [Int.toNat_of_nonneg ha, mul_one, Int.toNat_of_nonneg hb]
      exact ⟨rfl, rfl, by have := hD2; unfold D at this; linarith⟩
    have hdr := drain x y w 1 (by norm_num) _ n2 (by omega) _ hF
    have hre := reset x y w 1 (by norm_num) _ (by omega) _ hdr
    refine ⟨n2 + 2 * (S (n2+1)).toNat + 1, (S n2).toNat + (S (n2+1)).toNat + 1, by omega, ?_⟩
    simpa [add_assoc] using hre
  -- blocks
  let q : ℕ → ℕ := fun j => p + 2*K*j + j*j
  have hq : ∀ j, q (j+1) = q j + 2*(K + j) + 1 := fun j => by simp only [q]; ring
  have hblock : ∀ j, Fr x y w 1 (q j) 0 ((K + j : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero => simpa [q] using hK
    | succ j ih =>
      rw [hq]
      have := next_block x y w (q j) (by simp only [q]; omega) (K + j) ih
      simpa [add_assoc] using this
  have hinblock : ∀ j k, q j ≤ k → k < q (j+1) → S k ≤ ((K + j : ℕ) : ℤ) := by
    intro j k h1 h2
    rw [hq] at h2
    obtain ⟨r, rfl⟩ : ∃ r, k = q j + r := ⟨k - q j, by omega⟩
    have hw := walk x y w (q j) (by simp only [q]; omega) (K + j) (hblock j)
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      have := (hw t (by omega)).1
      rw [show q j + (t + t) = q j + 2*t by ring, this]
      exact_mod_cast (show t ≤ K + j by omega)
    · subst ht
      have := (hw t (by omega)).2.1
      rw [show q j + (2*t + 1) = q j + 2*t + 1 by ring, this]
      have : (0:ℤ) ≤ t := by positivity
      linarith
  have hupper : ∀ j k, p ≤ k → k < q (j+1) → S k ≤ ((K + j : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero => intro k h1 h2; exact hinblock 0 k (by simpa [q] using h1) h2
    | succ j ih =>
      intro k h1 h2
      by_cases hk : k < q (j+1)
      · have := ih k h1 hk
        exact this.trans (by exact_mod_cast (show K + j ≤ K + (j+1) by omega))
      · exact hinblock (j+1) k (by omega) h2
  -- the threshold
  set T := maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) p with hT
  have hT0 : 0 ≤ T := (nonneg x y w p).trans (le_maxUpTo x y w p p hp le_rfl)
  set j0 := T.toNat
  refine ⟨q j0, (K : ℤ)^2 - p - 1, fun n hn => ?_⟩
  set Z : ℤ := (n : ℤ) + ((K : ℤ)^2 - p - 1) with hZ
  have hZ0 : ((K + j0 : ℕ) : ℤ)^2 ≤ Z := by
    simp only [q] at hn
    have : (p : ℤ) + 2*K*j0 + j0*j0 + 1 ≤ n := by exact_mod_cast hn
    push_cast; nlinarith
  set r := Nat.sqrt Z.toNat with hr
  have hZn : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg (le_trans (by positivity) hZ0)
  have hr1 : ((r : ℤ))^2 ≤ Z := by
    rw [← hZn]; exact_mod_cast Nat.sqrt_le' Z.toNat
  have hr2 : Z < ((r : ℤ) + 1)^2 := by
    have := Nat.lt_succ_sqrt' Z.toNat
    rw [Nat.succ_eq_add_one] at this
    rw [← hZn]; exact_mod_cast this
  have hrK : K + j0 ≤ r := by
    rw [hr, Nat.le_sqrt']
    have : (((K + j0) ^ 2 : ℕ) : ℤ) ≤ (Z.toNat : ℤ) := by rw [hZn]; push_cast at hZ0 ⊢; exact hZ0
    exact_mod_cast this
  set j := r - K with hj
  have hrj : r = K + j := by omega
  have hlo : q j + 1 ≤ n := by
    have : (((K + j : ℕ) : ℤ))^2 ≤ Z := by rw [← hrj]; exact hr1
    simp only [q]
    have : (p : ℤ) + 2*K*j + j*j + 1 ≤ n := by push_cast at this; rw [hZ] at this; nlinarith
    exact_mod_cast this
  have hhi : n ≤ q (j+1) := by
    have : Z < (((K + j : ℕ) : ℤ) + 1)^2 := by rw [← hrj]; exact hr2
    simp only [q]
    have : (n : ℤ) ≤ p + 2*K*(j+1) + (j+1)*(j+1) := by push_cast at this; rw [hZ] at this; nlinarith
    exact_mod_cast this
  -- the maximum equals `K + j`
  have hmax : maxUpTo (x : ℤ) (y : ℤ) (w : ℤ) n = ((K + j : ℕ) : ℤ) := by
    apply le_antisymm
    · apply maxUpTo_le x y w _ (by positivity)
      intro k hk1 hk2
      by_cases hkp : k ≤ p
      · have := le_maxUpTo x y w p k hk1 hkp
        have hj0 : T ≤ ((K + j : ℕ) : ℤ) := by
          have : T ≤ (j0 : ℤ) := Int.self_le_toNat T
          have : (j0 : ℤ) ≤ ((K + j : ℕ) : ℤ) := by exact_mod_cast (show j0 ≤ K + j by omega)
          linarith
        linarith
      · by_cases hkq : k < q (j+1)
        · exact hupper j k (by omega) hkq
        · obtain rfl : k = q (j+1) := by omega
          rw [(hblock (j+1)).1]; positivity
    · have := le_maxUpTo x y w n (q j + 1) (by omega) hlo
      rwa [(hblock j).2.1] at this
  rw [hmax]
  symm
  rw [Int.floor_eq_iff]
  have hZr : ((n : ℝ) + (((K : ℤ)^2 - p - 1 : ℤ) : ℝ)) = (Z : ℝ) := by rw [hZ]; push_cast; ring
  have hv : (((K + j : ℕ) : ℤ) : ℝ) = (r : ℝ) := by rw [hrj]; push_cast; ring
  rw [hZr, hv]
  have hr1' : (r : ℝ)^2 ≤ (Z : ℝ) := by exact_mod_cast hr1
  have hr2' : (Z : ℝ) < ((r : ℝ) + 1)^2 := by exact_mod_cast hr2
  constructor
  · calc (r : ℝ) = Real.sqrt ((r : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Z : ℝ) := Real.sqrt_le_sqrt hr1'
  · calc Real.sqrt (Z : ℝ) < Real.sqrt (((r : ℝ) + 1)^2) :=
          Real.sqrt_lt_sqrt (le_trans (by positivity) hr1') hr2'
      _ = (r : ℝ) + 1 := Real.sqrt_sq (by positivity)

end


/-! ## Every gcd: scaling reduces to the primitive case -/

theorem seq_scale (g a b c : ℕ) : ∀ n,
    seq ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) n = (g : ℤ) * seq (a : ℤ) (b : ℤ) (c : ℤ) n
  | 0 => by simp [seq]
  | 1 => by show ((g*a : ℕ) : ℤ) = (g : ℤ) * (a : ℤ); push_cast; ring
  | 2 => by show ((g*b : ℕ) : ℤ) = (g : ℤ) * (b : ℤ); push_cast; ring
  | 3 => by show ((g*c : ℕ) : ℤ) = (g : ℤ) * (c : ℤ); push_cast; ring
  | n+4 => by
    show |seq ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) (n+3)
        - seq ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) (n+2)
        - seq ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) (n+1)|
      = (g : ℤ) * |seq (a : ℤ) (b : ℤ) (c : ℤ) (n+3) - seq (a : ℤ) (b : ℤ) (c : ℤ) (n+2)
        - seq (a : ℤ) (b : ℤ) (c : ℤ) (n+1)|
    rw [seq_scale g a b c (n+3), seq_scale g a b c (n+2), seq_scale g a b c (n+1), ← mul_sub,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ g)]

theorem maxUpTo_scale (g a b c : ℕ) : ∀ n,
    maxUpTo ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) n
      = (g : ℤ) * maxUpTo (a : ℤ) (b : ℤ) (c : ℤ) n
  | 0 => by simp [maxUpTo]
  | n+1 => by
    show max (maxUpTo ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) n)
        (seq ((g*a : ℕ) : ℤ) ((g*b : ℕ) : ℤ) ((g*c : ℕ) : ℤ) (n+1))
      = (g : ℤ) * max (maxUpTo (a : ℤ) (b : ℤ) (c : ℤ) n) (seq (a : ℤ) (b : ℤ) (c : ℤ) (n+1))
    rw [maxUpTo_scale g a b c n, seq_scale g a b c (n+1), mul_max_of_nonneg _ _ (by positivity)]

/-- An unbounded sequence has positive gcd and splits as `g` times a primitive sequence. -/
theorem primitive_part (x y w : ℕ) (hunb : ∀ B : ℤ, ∃ n : ℕ, 1 ≤ n ∧ B < seq x y w n) :
    ∃ g x' y' w' : ℕ, 0 < g ∧ g = Nat.gcd (Nat.gcd x y) w ∧ x = g*x' ∧ y = g*y' ∧ w = g*w' ∧
      Nat.gcd (Nat.gcd x' y') w' = 1 ∧
      ∀ B : ℤ, ∃ n : ℕ, 1 ≤ n ∧ B < seq x' y' w' n := by
  set g := Nat.gcd (Nat.gcd x y) w with hgdef
  have hgx : g ∣ x := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgy : g ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgw : g ∣ w := Nat.gcd_dvd_right _ _
  have hx : x = g * (x / g) := (Nat.mul_div_cancel' hgx).symm
  have hy : y = g * (y / g) := (Nat.mul_div_cancel' hgy).symm
  have hw : w = g * (w / g) := (Nat.mul_div_cancel' hgw).symm
  have hscale : ∀ n, seq (x : ℤ) (y : ℤ) (w : ℤ) n = (g : ℤ) * seq ((x/g : ℕ) : ℤ) ((y/g : ℕ) : ℤ) ((w/g : ℕ) : ℤ) n := by
    intro n
    have := seq_scale g (x/g) (y/g) (w/g) n
    rwa [← hx, ← hy, ← hw] at this
  have hg0 : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso
      obtain ⟨n, _, hn⟩ := hunb 0
      rw [hscale n, h] at hn
      simp at hn
    · exact h
  refine ⟨g, x/g, y/g, w/g, hg0, rfl, hx, hy, hw, ?_, ?_⟩
  · have hgxy : g ∣ Nat.gcd x y := Nat.gcd_dvd_left _ _
    rw [Nat.gcd_div hgx hgy, Nat.gcd_div hgxy hgw, ← hgdef, Nat.div_self hg0]
  · intro B
    obtain ⟨n, hn1, hn⟩ := hunb ((g : ℤ) * B)
    refine ⟨n, hn1, ?_⟩
    rw [hscale n] at hn
    exact lt_of_mul_lt_mul_left hn (by positivity)

/-- **Every unbounded sequence:** `M(n) = g · ⌊√(n + C)⌋` for large `n`, with `g = gcd(x, y, w)`.
Author: Youssef BERHAYLA (@Youssef000299), with the assistance of Claude. -/
theorem general (x y w : ℕ) (hunb : ∀ B : ℤ, ∃ n : ℕ, 1 ≤ n ∧ B < seq x y w n) :
    ∃ N : ℕ, ∃ C : ℤ, ∀ n : ℕ, N < n →
      maxUpTo x y w n
        = (Nat.gcd (Nat.gcd x y) w : ℤ) * Int.floor (Real.sqrt ((n : ℝ) + (C : ℝ))) := by
  obtain ⟨g, x', y', w', _, hg, hx, hy, hw, h1, hunb'⟩ := primitive_part x y w hunb
  obtain ⟨N, C, h⟩ := restricted x' y' w' h1 hunb'
  refine ⟨N, C, fun n hn => ?_⟩
  rw [← hg, ← h n hn, ← maxUpTo_scale g x' y' w' n, ← hx, ← hy, ← hw]

/-- **Cloitre's formula holds exactly for primitive triples.** For an unbounded sequence,
`M(n) = ⌊√(n + C)⌋` eventually, for some `C`, if and only if `gcd(x, y, w) = 1`.
Author: Youssef BERHAYLA (@Youssef000299), with the assistance of Claude. -/
theorem cloitre_iff (x y w : ℕ) (hunb : ∀ B : ℤ, ∃ n : ℕ, 1 ≤ n ∧ B < seq x y w n) :
    (∃ N : ℕ, ∃ C : ℤ, ∀ n : ℕ, N < n →
      maxUpTo x y w n = Int.floor (Real.sqrt ((n : ℝ) + (C : ℝ))))
      ↔ Nat.gcd (Nat.gcd x y) w = 1 := by
  constructor
  · rintro ⟨N, C, h⟩
    obtain ⟨N', C', h'⟩ := general x y w hunb
    set g := Nat.gcd (Nat.gcd x y) w
    let t : ℕ := g * (N + N' + C.natAbs + 1) + 1
    have := le_abs_self C
    have := abs_nonneg C
    have hgpos : 0 < g := by
      obtain ⟨g', _, _, _, hg'0, hg', -⟩ := primitive_part x y w hunb
      rw [hg'] at hg'0
      exact hg'0
    have htN : (N : ℤ) + N' + |C| + 1 ≤ t := by
      have : (N + N' + C.natAbs + 1 : ℕ) ≤ t := by
        dsimp [t]; nlinarith
      have hc : (C.natAbs : ℤ) = |C| := Int.natCast_natAbs C
      linarith
    have ht1 : (1 : ℤ) ≤ t := by linarith
    have hs : (t : ℤ) ≤ (t : ℤ)^2 := by nlinarith
    let n := ((t : ℤ)^2 - C).toNat
    have hn : (n : ℤ) = (t : ℤ)^2 - C := Int.toNat_of_nonneg (by linarith)
    have he := h n (by omega)
    have hr : (n : ℝ) + (C : ℝ) = (t : ℝ)^2 := by
      exact_mod_cast (show (n : ℤ) + C = (t : ℤ)^2 by omega)
    rw [hr, Real.sqrt_sq (by positivity), Int.floor_natCast] at he
    have hd := h' n (by omega)
    rw [he] at hd
    have hdvd : (g : ℤ) ∣ (t : ℤ) := ⟨_, hd⟩
    have h1 : (g : ℤ) ∣ 1 := by
      have : (t : ℤ) = g * (N + N' + C.natAbs + 1 : ℕ) + 1 := by dsimp only [t]; push_cast; try ring
      rw [this] at hdvd
      exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by exact_mod_cast h1))
  · intro h1
    exact restricted x y w h1 hunb

end OMA.A077653Restricted
