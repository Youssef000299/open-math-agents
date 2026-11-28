import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A402459, Youssef BERHAYLA with Codex.
For all n >= 8 the square of 29*3^n+55 consists of three separated
ternary blocks encoding 841, 3190, 3025, all with digits 0 and 1.
Appending 2s zeros never gives a shifted square. -/
namespace A402459.Spaced
private def M : Nat := 436987037193740033
private def mask7 : Nat := 46
private def mask11 : Nat := 907
private def mask13 : Nat := 5066
private def mask31 : Nat := 607817582
private def mask73 : Nat := 8674981804254103742143
private def mask41 : Nat := 1541984095855
private def mask61 : Nat := 1285833596561267594
private def mask271 : Nat := 1070170129917061269534067244170501571800492433988344313261710266379762369716723566
private def mask241 : Nat := 3473661774349927973045113911222309547033945831542940632685296528948670207
private def mask1181 : Nat := 25491553137243778511979737181698849195787958379100935660028359048436288593746998668178943242213318800467256337392588777751543108428821173101349768187304357632335314695697436746227839631176860659393263376993870333646483629267812677727931870353414814309364827201287696948848205017695090352283776795075842528744378768615502397086519730274542621603194268642074
private def allowed (v : Nat) : Bool :=
  (mask7.testBit (v % 7)) &&
  (mask11.testBit (v % 11)) &&
  (mask13.testBit (v % 13)) &&
  (mask31.testBit (v % 31)) &&
  (mask73.testBit (v % 73)) &&
  (mask41.testBit (v % 41)) &&
  (mask61.testBit (v % 61)) &&
  (mask271.testBit (v % 271)) &&
  (mask241.testBit (v % 241)) &&
  (mask1181.testBit (v % 1181))

private theorem test_mod (mask p : Nat) (hp : 0 < p) (hd : p ∣ M)
    (ht : ∀ i : Fin p, mask.testBit ((2*i.val*i.val+1)%p) = true) (y : Nat) :
    mask.testBit (((2*y*y+1)%M)%p) = true := by
  rw [Nat.mod_mod_of_dvd _ hd]
  have hy : y ≡ y%p [MOD p] := (Nat.mod_modEq _ _).symm
  have e := ((Nat.ModEq.refl 2).mul hy |>.mul hy).add (Nat.ModEq.refl 1)
  rw [show (2*y*y+1)%p = (2*(y%p)*(y%p)+1)%p from e]
  exact ht ⟨y%p, Nat.mod_lt _ hp⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem allowed_square (y : Nat) : allowed ((2*y*y+1)%M) = true := by
  simp only [allowed, Bool.and_eq_true]
  repeat' constructor
  · exact test_mod _ 7 (by decide) (by decide) (by decide) y
  · exact test_mod _ 11 (by decide) (by decide) (by decide) y
  · exact test_mod _ 13 (by decide) (by decide) (by decide) y
  · exact test_mod _ 31 (by decide) (by decide) (by decide) y
  · exact test_mod _ 73 (by decide) (by decide) (by decide) y
  · exact test_mod _ 41 (by decide) (by decide) (by decide) y
  · exact test_mod _ 61 (by decide) (by decide) (by decide) y
  · exact test_mod _ 271 (by decide) (by decide) (by decide) y
  · exact test_mod _ 241 (by decide) (by decide) (by decide) y
  · exact test_mod _ 1181 (by decide) (by decide) (by decide) y

private def coefficient (w : Nat) := 3869*w*w+6380*w+6050

set_option maxRecDepth 32000 in
set_option maxHeartbeats 40000000 in
private theorem grid : ∀ i : Fin 120, ∀ j : Fin 60,
    allowed ((coefficient (3^i.val)*9^j.val)%M) = false := by decide

private theorem cycle (b t k : Nat) (h : b^t ≡ 1 [MOD M]) :
    b^k ≡ b^(k%t) [MOD M] := by
  have e := (Nat.ModEq.refl (b^(k%t)) (n := M)).mul (h.pow (k/t))
  simpa only [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] using e

theorem no_spaced_shift (n s y : Nat) :
    2*y*y+1 ≠ coefficient (3^n)*9^s := by
  intro h
  have e := cycle 3 120 n (by decide)
  have ew := ((((Nat.ModEq.refl 3869).mul e).mul e).add
    ((Nat.ModEq.refl 6380).mul e)).add (Nat.ModEq.refl 6050)
  have eqv := ew.mul (cycle 9 60 s (by decide))
  have good := allowed_square y
  rw [h] at good
  have hr : (coefficient (3^n)*9^s)%M =
    (coefficient (3^(n%120))*9^(s%60))%M := eqv
  rw [hr, grid ⟨n%120, Nat.mod_lt _ (by decide)⟩ ⟨s%60, Nat.mod_lt _ (by decide)⟩] at good
  exact Bool.noConfusion good

private theorem twice_shift (ds : List ℕ) :
    2*Nat.ofDigits 3 (ds.map (fun d => d+1))+1 =
    2*Nat.ofDigits 3 ds + 3^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem no_square_after_digit_shift (n s : ℕ) (hn : 8 ≤ n) :
    ¬ IsSquare (Nat.ofDigits (3:ℕ) ((Nat.digits 3
      ((29*3^n+55)^2 * 9^s)).map (fun d => d+1))) := by
  let x : ℕ := 29*3^n+55
  have ht : 55 ≤ (3:ℕ)^n :=
    le_trans (by decide : 55 ≤ 3^8) (Nat.pow_le_pow_right (by decide) hn)
  have hx : x^2 ≠ 0 := by dsimp [x]; positivity
  have hl : 3^(2*n+6) ≤ x^2 := by
    rw [pow_add 3, Nat.mul_comm 2 n, pow_mul]
    dsimp [x]
    nlinarith
  have hu : x^2 < 3^((2*n+6)+1) := by
    rw [show 2*n+6+1=2*n+7 by omega, pow_add 3, Nat.mul_comm 2 n, pow_mul]
    dsimp [x]
    nlinarith [Nat.mul_self_le_mul_self (show 29*3^n+55 ≤ 30*3^n by omega)]
  have hlen := Nat.length_digits 3 (x^2) (by decide) hx
  rw [Nat.log_eq_of_pow_le_of_lt_pow hl hu] at hlen
  have hp : (3:ℕ)^(2*s) = 9^s := by rw [pow_mul]; rfl
  have hd : (Nat.digits 3 (x^2*9^s)).length = 2*s+(2*n+6+1) := by
    rw [Nat.mul_comm, ← hp, Nat.digits_base_pow_mul (by decide) (by omega : 0<x^2),
      List.length_append, List.length_replicate, hlen]
  rintro ⟨y, hy⟩
  have h := twice_shift (Nat.digits 3 (x^2*9^s))
  rw [hy, Nat.ofDigits_digits, hd, pow_add 3 (2*s), hp,
    show 2*n+6+1=2*n+7 by omega, pow_add 3 (2*n), Nat.mul_comm 2 n, pow_mul] at h
  apply no_spaced_shift n s y
  dsimp [x] at h
  dsimp [coefficient]
  calc
    _ = 2*((29*3^n+55)^2*9^s)+9^s*((3^n)^2*3^7) := by simpa [Nat.mul_assoc] using h
    _ = _ := by ring

end A402459.Spaced
