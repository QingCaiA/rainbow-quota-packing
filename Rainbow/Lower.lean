import Rainbow.Charge
import Rainbow.Ladder
import Rainbow.LowerSizes

open Filter Finset
namespace Rainbow.Tiers
variable {k n p t u m e : ℕ} {w : Fin k → ℕ} {c : Fin n → Fin n → Fin k}
  {X Y : Finset (Fin n)} {F : Finset (Finset (Fin n × Fin n))}
  {E : Finset (Fin n × Fin n)}

noncomputable def allowance (k n : ℕ) :=
  ⌊256*((n^2/k+1:ℕ):ℝ)*(1+Real.log n)⌋₊

private lemma charge_missing (sym : ∀ x y, c x y = c y x) (S : Finset (Fin n))
    (D : Finset (Fin k)) :
    mass c univ D ≤ mass c S D + 2*((univ \ S).card*n) := by
  apply (mass_drop sym D (subset_univ S)).trans
  have rows : (∑ x ∈ univ \ S, (nbr c univ D x).card) ≤ ∑ _ ∈ univ \ S, n :=
    sum_le_sum fun x _ => by simpa using card_le_univ (nbr c univ D x)
  rw [sum_const,smul_eq_mul] at rows
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ rows) _

/-- Each quota level imposes a separate positive *volume*, even after the
choice of the two sides and any overlapping sets of crossing edges. -/
theorem profile_error {a b A : ℕ}
    (np : 1 ≤ n) (h : Exact w c) (all : ∀ i, w i ≤ A)
    (group : ∃ D : Finset (Fin k), D.card = m ∧ ∀ i ∈ D, w i = a)
    (dis : Disjoint X Y) (xn : ¬ RingIn c X ∅ 3) (yn : ¬ RingIn c Y ∅ 3)
    (cv : Cover c X Y F E) (ap : 1 ≤ a) (small : 2048*a ≤ m)
    (room : 8*F.card*b ≤ m*a)
    (logs : 1024*(A:ℝ)*(1+Real.log n) ≤ (m:ℝ)*a)
    (holes : 4*(E.card + (univ \ (X ∪ Y)).card*n) ≤ m*a) :
    m*a ≤ 4*band F b a := by
  obtain ⟨D,d,hw⟩ := group
  have tot : mass c univ D = 2*(m*a) := by
    rw [mass_sum]
    have eq : (∑ i ∈ D, mass c univ {i}) = ∑ _ ∈ D, 2*a :=
      sum_congr rfl fun i hi => by rw [h.2,hw i hi]
    rw [eq,sum_const,smul_eq_mul,d]
    ring
  have loss := charge_missing h.1 (X ∪ Y) D
  rw [tot] at loss
  have sub := subset_univ (X ∪ Y)
  have top (i) : mass c (X ∪ Y) {i} ≤ 2*A :=
    (mass_mono sub Subset.rfl).trans ((h.2 i).le.trans (Nat.mul_le_mul_left _ (all i)))
  have low (i) (hi : i ∈ D) : mass c (X ∪ Y) {i} ≤ 2*a :=
    (mass_mono sub Subset.rfl).trans (by rw [h.2,hw i hi])
  have count := volume h.1 dis cv xn yn top low loss np
    (by simpa using card_le_card sub) ap small room logs
  omega

theorem obstruction (np : 1 ≤ n) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (last : 2048*(t*u^p) ≤ m) (ratio : 8*p*n ≤ m*u)
    (logs : 1024*((n^2/k+1:ℕ):ℝ)*(1+Real.log n) ≤ (m:ℝ)*t)
    (all : ∀ i, w i ≤ n^2/k+1)
    (groups : ∀ j : ℕ, j ≤ p → ∃ D : Finset (Fin k), D.card = m ∧ ∀ i ∈ D, w i = t*u^j)
    (h : Exact w c) (budget : 4*e ≤ m*t) : ¬ Relaxed p e c := by
  rintro ⟨X,Y,F,E,dis,xn,yn,cv,cap,num,holes⟩
  rw [Fintype.card_fin] at cap holes
  let a := fun j : ℕ => t*u^j
  let b := fun j : ℕ => if j = 0 then 0 else a (j-1)
  have mono {i j : ℕ} (ij : i ≤ j) : a i ≤ a j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu ij)
  have sep {i j : ℕ} (ij : i < j) : a i ≤ b j := by
    rw [show b j = a (j-1) by simp [b,show j ≠ 0 by omega]]
    exact mono (by omega)
  have pos (j) (hj : j ∈ range (p+1)) : 0 < band F (b j) (a j) := by
    have jp : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
    have ta : t ≤ a j := by simpa [a] using mono (Nat.zero_le j)
    have small := (Nat.mul_le_mul_left 2048 (mono jp)).trans last
    have room : 8*F.card*b j ≤ m*a j := by
      by_cases z : j = 0
      · simp [b,z]
      have aj : a j = u*b j := by
        simp only [b,if_neg z,a]
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),pow_succ]
        ring
      have enough : 8*F.card ≤ m*u := by linarith only [cap,ratio]
      rw [aj,← mul_assoc]
      exact Nat.mul_le_mul_right _ enough
    have mt := Nat.mul_le_mul_left m ta
    have lg := logs.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ta) (Nat.cast_nonneg (α:=ℝ) m))
    have q := profile_error np h all (groups j jp) dis xn yn cv (ht.trans ta)
      small room lg ((Nat.mul_le_mul_left _ holes).trans (budget.trans mt))
    change m*a j ≤ 4*band F (b j) (a j) at q
    have mp : 0 < m := by omega
    have ma := Nat.mul_pos mp (ht.trans ta)
    omega
  have wcount := widths F (range (p+1)) b a (fun i _ j _ ne =>
    (lt_or_gt_of_ne ne).imp (fun a => sep a) (fun a => sep a)) pos
  rw [card_range] at wcount
  omega

theorem finite_lower (hk : 1 ≤ k) (hn : 2*k ≤ n) (ht : 1 ≤ t) (hu : 1 ≤ u)
    (hm : 2*((p+1)*m) ≤ k) (fit : t*u^p ≤ k)
    (last : 2048*(t*u^p) ≤ m) (ratio : 8*p*n ≤ m*u)
    (logs : 1024*((n^2/k+1:ℕ):ℝ)*(1+Real.log n) ≤ (m:ℝ)*t) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∃ c, Exact (n:=n) w c) ∧
      ∀ c, Exact (n:=n) w c → ¬ Relaxed p (allowance k n) c := by
  obtain ⟨w,s,a,g⟩ := ladder p k n t u m hk hn ht hu hm fit
  have np : 1 ≤ n := by omega
  have ln := Real.log_nonneg (by exact_mod_cast np : (1:ℝ) ≤ n)
  have fl : (allowance k n:ℝ) ≤ 256*((n^2/k+1:ℕ):ℝ)*(1+Real.log n) :=
    Nat.floor_le (by positivity)
  have cost : 4*allowance k n ≤ m*t := by
    exact_mod_cast (show 4*(allowance k n:ℝ) ≤ (m:ℝ)*t by linarith only [fl,logs])
  exact ⟨w,s,any_budget hk w s,fun _ h => obstruction np ht hu last ratio logs a g h cost⟩

theorem lower (p : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊scale p k / L⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∃ c, Exact (n:=n) w c) ∧
        ∀ c, Exact (n:=n) w c → ¬ Relaxed p (allowance k n) c := by
  obtain ⟨L,l,h⟩ := lowerSizes p
  refine ⟨L,l,?_⟩
  filter_upwards [h] with k a
  obtain ⟨t,u,m,hk,hn,ht,hu,hm,fit,last,ratio,logs⟩ := a
  exact finite_lower hk hn ht hu hm fit last ratio logs

end Rainbow.Tiers
