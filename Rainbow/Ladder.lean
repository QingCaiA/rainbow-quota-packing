import Rainbow.UpperCuts
import Rainbow.AnyBudget

/-!
Prescribe arbitrary bounded class sizes on disjoint groups of labels.
The equal division of the remaining balance adapts the argument of
Rainbow.ChainRate.distribute_two in rainbow-cactus-chains.
-/

open Finset
namespace Rainbow.Tiers

private lemma blocks {k m : ℕ} (a : ℕ → ℕ) (r : ℕ) (I : Finset (Fin k))
    (size : I.card = r*m) (cap : ∀ j < r, a j ≤ k) :
    ∃ (f : Fin k → ℕ) (D : ℕ → Finset (Fin k)),
      (∀ i ∈ I, f i ≤ k) ∧
      (∀ j < r, D j ⊆ I ∧ (D j).card = m ∧ ∀ i ∈ D j, f i = a j) ∧
      ∀ i j, i < j → j < r → Disjoint (D i) (D j) := by
  induction r generalizing I with
  | zero => exact ⟨fun _ => 0, fun _ => ∅, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨T,sub,count⟩ := exists_subset_card_eq (s := I) (n := m) (by omega)
    obtain ⟨f,D,fc,df,dj⟩ := ih (I \ T) (by rw [card_sdiff sub]; omega)
      (fun j hj => cap j (by omega))
    let E := fun j => if j = r then T else D j
    have prev (j) (hj : j < r) : E j = D j := if_neg (ne_of_lt hj)
    have last : E r = T := if_pos rfl
    refine ⟨fun i => if i ∈ T then a r else f i, E, ?_, ?_, ?_⟩
    · intro i hi
      change (if i ∈ T then a r else f i) ≤ k
      split
      · exact cap _ (by omega)
      · exact fc _ (mem_sdiff.mpr ⟨hi,by assumption⟩)
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · rw [prev _ lt]
        obtain ⟨hs,hc,ha⟩ := df j lt
        refine ⟨hs.trans sdiff_subset,hc,fun i hi => ?_⟩
        change (if i ∈ T then a r else f i) = a j
        rw [if_neg (mem_sdiff.mp (hs hi)).2,ha i hi]
      · subst j
        rw [last]
        exact ⟨sub,count,fun _ hi => if_pos hi⟩
    intro i j ij hj
    have il : i < r := by omega
    rw [prev i il]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
    · rw [prev j lt]
      exact dj _ _ ij lt
    · subst j
      rw [last]
      exact Disjoint.mono_left (df i il).1 sdiff_disjoint

/-- Any list of r sizes at most k, repeated m times each, fits when it
uses at most half the labels. The remaining quotas differ by at most one. -/
theorem prescribe (r k n m : ℕ) (a : ℕ → ℕ)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (hm : 2*(r*m) ≤ k) (cap : ∀ j < r, a j ≤ k) :
    ∃ (w : Fin k → ℕ) (D : ℕ → Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ j < r, (D j).card = m ∧ ∀ i ∈ D j, w i = a j) ∧
      ∀ i j, i < j → j < r → Disjoint (D i) (D j) := by
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := r*m)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨f,D,fc,df,dj⟩ := blocks a r I hI cap
  let E := n.choose 2 - ∑ i ∈ I, f i
  let q := k-r*m
  have hq : 0 < q := by unfold q; omega
  have hqk : k ≤ 2*q := by unfold q; omega
  have hC : Iᶜ.card = q := by rw [card_compl,Fintype.card_fin,hI]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq
    (s := Iᶜ) (n := E%q) (by rw [hC]; exact (Nat.mod_lt _ hq).le)
  have affordable : (∑ i ∈ I, f i) ≤ n.choose 2 := by
    refine (sum_le_sum fc).trans ?_
    rw [sum_const,smul_eq_mul,hI,Nat.choose_two_right,
      Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsmall : k ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ I then f i else E/q + if i ∈ S then 1 else 0
  have same (i) (hi : i ∈ I) : w i = f i := if_pos hi
  have hrest : (∑ i ∈ Iᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hS]
        simp [hC,hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w,D,?_,?_,?_,dj⟩
  · rw [← sum_add_sum_compl I,sum_congr rfl same,hrest]
    exact Nat.add_sub_of_le affordable
  · intro i
    by_cases hi : i ∈ I
    · rw [same i hi]
      exact (fc i hi).trans (hsmall.trans (Nat.le_succ _))
    simp only [w,if_neg hi]
    split <;> omega
  · intro j hj
    obtain ⟨sub,count,vals⟩ := df j hj
    exact ⟨count,fun i hi => (same i (sub hi)).trans (vals i hi)⟩

/-- One exact histogram contains all p+1 geometric scales simultaneously. -/
theorem ladder (p k n t u m : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hm : 2*((p+1)*m) ≤ k) (last : t*u^p ≤ k) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      ∀ j : ℕ, j ≤ p → ∃ D : Finset (Fin k), D.card = m ∧ ∀ i ∈ D, w i = t*u^j := by
  have cap (j) (hj : j < p+1) : t*u^j ≤ k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.le_of_lt_succ hj))
      (Nat.zero_le 1 |>.trans ht)).trans last
  obtain ⟨w,D,ws,bound,vals,_⟩ := prescribe (p+1) k n m (fun j => t*u^j) hk hn hm cap
  exact ⟨w,ws,bound,fun j hj => ⟨D j,vals j (Nat.lt_succ_of_le hj)⟩⟩

end Rainbow.Tiers
