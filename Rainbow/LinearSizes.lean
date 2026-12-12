import Rainbow.Gauge
import Mathlib.Data.Nat.Log

/-! Dyadic scales for a host of linear order. -/
open Filter Real
namespace Rainbow.Tiers

private lemma fourthRoot {k : ℕ} (hk : 1 ≤ k) :
    let r := 2^(Nat.log 2 k / 4)
    r^4 ≤ k ∧ k < (2*r)^4 := by
  constructor
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      Nat.log 2 k / 4 * 4 ≤ Nat.log 2 k)).trans (Nat.pow_log_le_self 2 (by omega))
  · apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    rw [← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The dyadic fourth root absorbs the logarithmic charge on every
fixed linear scale. Only the growth comparison (log k)^8 ≤ k is needed. -/
theorem linearSizes (C : ℕ) (hc : 2 ≤ C) :
    ∀ᶠ k : ℕ in atTop,
      let n := C*k
      let r := 2^(Nat.log 2 k / 4)
      ∃ m : ℕ, 1 ≤ r ∧ 1 ≤ k ∧ 2*k ≤ n ∧ r^4 ≤ k ∧
        2*(r*m) ≤ k ∧ k ≤ 4*(r*m) ∧ 16384 ≤ r ∧
        4096*((n^2/k+1:ℕ):ℝ)*(1+Real.log n) ≤ (k:ℝ)*r := by
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular 5, eventually_ge_atTop C,
    logs.eventually (eventually_ge_atTop (24576*((C:ℝ)^2+1)))] with k h ck large
  let n := C*k
  let r := 2^(Nat.log 2 k / 4)
  let m := k/(2*r)
  have hk := h.pos
  have hn : 2*k ≤ n := Nat.mul_le_mul_right _ hc
  obtain ⟨rk,kr⟩ := fourthRoot hk
  have hl := h.lower
  have ln : 0 ≤ log k := by linarith only [hl]
  have square : (log k)^2 ≤ 2*(r:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, show 2*4 = (7:ℕ)+1 by decide, pow_succ]
    calc
      _ ≤ gauge 5 k ^ 7 * log k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ln h.upper _) ln
      _ = k := h.eq
      _ ≤ _ := by exact_mod_cast kr.le
  have big : 16384 ≤ r := by
    have hi : 24576 ≤ log k := by linarith only [large,sq_nonneg (C:ℝ)]
    exact_mod_cast (show (16384:ℝ) ≤ r by
      linarith only [square,pow_le_pow_left₀ (by norm_num) hi 2])
  have rp : 1 ≤ r := by omega
  have mp : 1 ≤ m := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*r)).mpr
    apply le_trans _ rk
    have lo : 2*r ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    rw [one_mul]
    exact lo.trans (Nat.pow_le_pow_right rp (by decide))
  have low : 2*(r*m) ≤ k := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have high : k ≤ 4*(r*m) := by
    have rem : k < m*(2*r) + 2*r := Nat.lt_div_mul_add (by positivity)
    linarith only [rem, Nat.le_mul_of_pos_right (2*r) mp]
  refine ⟨m,rp,hk,hn,rk,low,high,big,?_⟩
  have cost : ((n^2/k+1:ℕ):ℝ) ≤ ((C:ℝ)^2+1)*k := by
    have s : n^2/k+1 ≤ (C^2+1)*k := by
      have d : n^2/k ≤ C^2*k := by
        apply le_of_mul_le_mul_right _ (show 0 < k from hk)
        exact (Nat.div_mul_le_self _ _).trans_eq (by unfold n; ring)
      rw [add_mul,one_mul]
      omega
    exact_mod_cast s
  have logn : 1+log n ≤ 3*log k := by
    have nc : (n:ℝ) ≤ (k:ℝ)^2 := by
      exact_mod_cast (show n ≤ k^2 by rw [sq]; exact Nat.mul_le_mul_right k ck)
    have e := log_le_log (by exact_mod_cast (show 0 < n by omega)) nc
    rw [log_pow] at e
    norm_num at e
    linarith only [e,hl]
  have absorb : 12288*((C:ℝ)^2+1)*log k ≤ r := by
    linarith only [square,mul_le_mul_of_nonneg_right large ln]
  linarith only [mul_le_mul_of_nonneg_left logn (Nat.cast_nonneg (α := ℝ) (n^2/k+1)),
    mul_le_mul_of_nonneg_right cost ln,mul_le_mul_of_nonneg_left absorb (Nat.cast_nonneg k)]

end Rainbow.Tiers
