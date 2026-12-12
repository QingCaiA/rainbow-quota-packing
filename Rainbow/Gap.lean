import Rainbow.Results
import Mathlib.Data.Nat.Log
open Filter Finset
namespace Rainbow.Tiers

theorem gap (p : ℕ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C*scale (p+1) k < scale p k := by
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular p,regular (p+1), logs.eventually (eventually_gt_atTop (C^(p+2)))]
    with k a b h
  have gp := b.big
  have kp := a.pos
  have lg : 0 < Real.log k := by linarith only [a.lower]
  have eq : gauge (p+1) k ^ (p+2) * gauge (p+1) k = gauge p k ^ (p+2) := by
    apply mul_right_cancel₀ lg.ne'
    rw [← pow_succ,show p+2+1 = p+1+2 by omega,b.eq,a.eq]
  have less : C*gauge (p+1) k < gauge p k := by
    by_contra! ge
    have pow := pow_le_pow_left₀ (by linarith only [a.big] : 0 ≤ gauge p k) ge (p+2)
    rw [mul_pow,← eq,mul_comm _ (gauge (p+1) k)] at pow
    exact (not_le_of_gt (h.trans_le b.upper))
      (le_of_mul_le_mul_right pow (by positivity))
  unfold scale
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left less (by positivity)

/-- One and the same histogram separates the two adjacent levels.
Every histogram at this order has the stronger form with p+1 groups. -/
theorem separation (p : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊scale p k / L⌋₊
      Universal (p+1) k n ∧
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c, Exact (n:=n) w c ∧ Template (p+1) c) ∧
        ∀ c, Exact (n:=n) w c → ¬ Relaxed p (allowance k n) c := by
  obtain ⟨L,lp,lo⟩ := lower p
  obtain ⟨M,_,up⟩ := upper (p+1)
  refine ⟨L,lp,?_⟩
  filter_upwards [lo,up,gap p ((L:ℝ)*M)] with k h t g
  obtain ⟨N,lim,u⟩ := t
  have fit : N ≤ ⌊scale p k / L⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : (0:ℝ) < L)).mpr
    linarith only [g,mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg (α:=ℝ) L)]
  obtain ⟨w,s,_,a⟩ := h
  exact ⟨fun n hn => u n (fit.trans hn),w,s,u _ fit w s,a⟩

theorem linear {k : ℕ} (hk : 4096 ≤ k) : Universal (Nat.log 64 k + 1) k (640*k) := by
  have hp : Nat.log 64 k + 1 ≤ k := Nat.log_lt_self _ (by omega)
  rw [show 640*k = 10*k*64 by ring]
  apply finite_upper le_rfl hk hp
  rw [Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 64) k)]
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (64:ℝ)⁻¹)
  rw [Real.log_inv] at l
  norm_num at l ⊢
  linarith

end Rainbow.Tiers
