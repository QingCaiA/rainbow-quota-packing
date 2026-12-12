import Rainbow.Gauge

/-! Integer parameters for a fixed number of tiers. -/

open Filter Real
namespace Rainbow.Tiers

private lemma tierLogCost {k n m t B : ℕ} {q : ℝ}
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : 1 ≤ B) (hl : 1 ≤ log k)
    (qk : q ≤ k)
    (reserve : 8192*(k:ℝ) ≤ B*m)
    (size : (n:ℝ)*B ≤ k*q) (ht : q^2*log k ≤ B*t) :
    1024*((n^2/k+1:ℕ):ℝ)*(1+log n) ≤ (m:ℝ)*t := by
  let A := n^2/k+1
  have ak : (A:ℝ)*k ≤ 2*(n:ℝ)^2 := by
    have hi : k ≤ n^2 := (show k ≤ n by omega).trans
      (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega))
    have bd : A*k ≤ 2*n^2 := by
      have d := Nat.div_mul_le_self (n^2) k
      unfold A
      rw [add_mul, one_mul]
      omega
    exact_mod_cast bd
  have br : (1:ℝ) ≤ B := by exact_mod_cast hb
  have nk : (n:ℝ) ≤ (k:ℝ)^2 := by
    linarith only [size, mul_le_mul_of_nonneg_left br (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left qk (Nat.cast_nonneg k)]
  have ln : 1+log n ≤ 3*log k := by
    have e := log_le_log (by exact_mod_cast (show 0 < n by omega)) nk
    rw [log_pow] at e
    norm_num at e
    linarith only [e, hl]
  have scaled : (A:ℝ)*k*(B:ℝ)^2 ≤ 2*(k:ℝ)^2*q^2 := by
    linarith only [mul_le_mul_of_nonneg_right ak (sq_nonneg (B:ℝ)),
      pow_le_pow_left₀ (by positivity) size 2]
  have lk : 0 ≤ log k := by linarith only [hl]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)*(B:ℝ)^2)
  linarith only [
    mul_le_mul_of_nonneg_left ln (by positivity : (0:ℝ) ≤ (A:ℝ)*k*(B:ℝ)^2),
    mul_le_mul_of_nonneg_right scaled lk,
    mul_le_mul_of_nonneg_left ht (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right reserve (by positivity : (0:ℝ) ≤ (k:ℝ)*B*t),
    show (0:ℝ) ≤ (k:ℝ)^2*B*t by positivity]

private lemma tierProduct {k B p t u : ℕ} {q : ℝ}
    (hb : 1 ≤ B) (hl : 1 ≤ log k) (qb : (B:ℝ) ≤ q)
    (qu : (u:ℝ) ≤ q) (eq : q^(p+2)*log k = k)
    (ht : t = ⌈q^2*log k/B⌉₊) :
    1 ≤ t ∧ q^2*log k ≤ (B:ℝ)*t ∧ (B:ℝ)*(t*(u:ℝ)^p) ≤ 2*k := by
  have bp : 0 < (B:ℝ) := by positivity
  have bq : (1:ℝ) ≤ q := (show (1:ℝ) ≤ B by exact_mod_cast hb).trans qb
  have one : 1 ≤ q^2*log k/B := by
    rw [le_div_iff₀ bp, one_mul]
    exact qb.trans ((by rw [sq]; exact le_mul_of_one_le_right (by positivity) bq :
      q ≤ q^2).trans (le_mul_of_one_le_right (sq_nonneg q) hl))
  have low : q^2*log k/B ≤ (t:ℝ) := by rw [ht]; exact Nat.le_ceil _
  have high : (t:ℝ) ≤ 2*(q^2*log k/B) := by
    have y : (t:ℝ) < q^2*log k/B+1 := by
      rw [ht]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith only [one, y]
  refine ⟨by exact_mod_cast one.trans low, ?_, ?_⟩
  · rw [mul_comm (B:ℝ)]
    exact (div_le_iff₀ bp).mp low
  · rw [← mul_div_assoc, le_div_iff₀ bp] at high
    rw [pow_add] at eq
    linarith only [eq,
      mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ q^p),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) qu p)
        (by positivity : (0:ℝ) ≤ (B:ℝ)*t)]

/-- One integer witness for each sufficiently large colour count, including
the case of zero tiers. The divisor can depend on the number of tiers. -/
theorem lowerSizes (p : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊scale p k / L⌋₊
      ∃ t u m : ℕ, 1 ≤ k ∧ 2*k ≤ n ∧ 1 ≤ t ∧ 1 ≤ u ∧
        2*((p+1)*m) ≤ k ∧ t*u^p ≤ k ∧ 2048*(t*u^p) ≤ m ∧ 8*p*n ≤ m*u ∧
        1024*((n^2/k+1:ℕ):ℝ)*(1+log n) ≤ (m:ℝ)*t := by
  let P := 2*(p+1)
  let B := 16384*P
  let L := B*(p+1)
  have pp : 1 ≤ P := by unfold P; omega
  have hb : 1 ≤ B := by unfold B; omega
  have bl : B ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have lp : 0 < L := hb.trans bl
  refine ⟨L,lp,?_⟩
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular p, logs.eventually (eventually_ge_atTop (2*(L:ℝ))),
    eventually_ge_atTop P] with k h lg pk
  let q := gauge p k
  let n := ⌊scale p k / L⌋₊
  let m := k/P
  let t := ⌈q^2*log k/B⌉₊
  let u := ⌊q⌋₊
  have hk := h.pos
  have qp : 1 ≤ q := h.lower.trans h.upper
  have ql : 2*(L:ℝ) ≤ q := lg.trans h.upper
  have qb : (B:ℝ) ≤ q := by
    have b : (B:ℝ) ≤ L := by exact_mod_cast bl
    linarith only [ql,b,show (0:ℝ) ≤ L by positivity]
  have qk : q ≤ k := by
    have a : q ≤ q^(p+2) := by simpa using pow_le_pow_right₀ qp (show 1 ≤ p+2 by omega)
    exact a.trans ((le_mul_of_one_le_right (by positivity) h.lower).trans_eq h.eq)
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le pp).mpr (by simpa)
  have reserve : 8192*k ≤ B*m := by
    have x : k < m*P+P := Nat.lt_div_mul_add pp
    have y : P ≤ P*m := Nat.le_mul_of_pos_right _ mp
    unfold B
    linarith only [x,y]
  have kr : 8192*(k:ℝ) ≤ B*m := by exact_mod_cast reserve
  have lr : 0 < (L:ℝ) := by positivity
  have hn : 2*k ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ lr]
    unfold scale
    push_cast
    change 2*(k:ℝ)*L ≤ k*q
    linarith only [mul_le_mul_of_nonneg_left ql (Nat.cast_nonneg k)]
  have cut : (n:ℝ)*L ≤ k*q :=
    (le_div_iff₀ lr).mp (Nat.floor_le (show 0 ≤ scale p k / L by
      change 0 ≤ (k:ℝ)*q/L
      positivity))
  have size : (n:ℝ)*B ≤ k*q :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast bl : (B:ℝ) ≤ L)
      (Nat.cast_nonneg n)).trans cut
  have up : 1 ≤ u := Nat.le_floor (by simpa using qp)
  have qu : (u:ℝ) ≤ q := Nat.floor_le (by positivity)
  obtain ⟨tp,ht,hu⟩ := tierProduct (t:=t) hb h.lower qb qu h.eq rfl
  have prod : 2048*(t*u^p) ≤ m := by
    have e : B*(t*u^p) ≤ 2*k := by exact_mod_cast hu
    apply le_of_mul_le_mul_left _ (show 0 < B from hb)
    linarith only [reserve,e,Nat.zero_le k]
  have width : 8*p*n ≤ m*u := by
    have uq : q ≤ 2*(u:ℝ) := by
      have z : q < (u:ℝ)+1 := Nat.lt_floor_add_one _
      have v : (1:ℝ) ≤ u := by exact_mod_cast up
      linarith only [z,v]
    have cnt : (n:ℝ)*B*p ≤ k*q := by
      unfold L at cut
      push_cast at cut
      linarith only [cut,show (0:ℝ) ≤ (n:ℝ)*B by positivity]
    have e : n*B*p ≤ 2*k*u := by
      exact_mod_cast (show (n:ℝ)*B*p ≤ 2*k*(u:ℝ) by
        linarith only [cnt,mul_le_mul_of_nonneg_left uq (Nat.cast_nonneg k)])
    apply le_of_mul_le_mul_left _ (show 0 < B from hb)
    linarith only [e,Nat.mul_le_mul_right u reserve,Nat.zero_le (k*u)]
  have colors : 2*((p+1)*m) ≤ k := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  exact ⟨t,u,m,hk,hn,tp,up,colors,by
    have mk : m ≤ k := Nat.div_le_self _ _
    omega,prod,width,tierLogCost hk hn hb h.lower qk kr size ht⟩

end Rainbow.Tiers
