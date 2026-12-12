import Rainbow.UpperCuts

/-! Counting possible totals when summands may repeat. -/

open Finset
namespace Rainbow.Tiers

/-- At each step either discard a denomination or take it once. -/
noncomputable def sumTree (n : ℕ) : Finset ℕ → ℕ → Finset ℕ :=
  Nat.rec (motive := fun _ => Finset ℕ → ℕ → Finset ℕ) (fun _ _ => {0})
    (fun _ prev W d => if h : W.Nonempty ∧ 0 < d then
        prev (W.erase h.1.choose) d ∪ (prev W (d-1)).image (h.1.choose + ·)
      else {0}) n

/-- All totals of at most d summands from W, with repetitions allowed. -/
noncomputable def spectrum (W : Finset ℕ) (d : ℕ) : Finset ℕ :=
  sumTree (W.card+d) W d

private lemma step_tree (n : ℕ) (W : Finset ℕ) (d : ℕ) :
    sumTree (n+1) W d = if h : W.Nonempty ∧ 0 < d then
        sumTree n (W.erase h.1.choose) d ∪ (sumTree n W (d-1)).image (h.1.choose + ·)
      else {0} := rfl

private lemma tree_card (n : ℕ) (W : Finset ℕ) (d : ℕ) : (sumTree n W d).card ≤ 2^n := by
  induction n generalizing W d with
  | zero => exact le_refl _
  | succ n ih =>
    rw [step_tree]
    split
    · rw [pow_succ,mul_two]
      exact (card_union_le _ _).trans (Nat.add_le_add (ih _ _) (card_image_le.trans (ih _ _)))
    · rw [card_singleton]
      exact Nat.one_le_pow _ _ (by decide)

theorem spectrum_card (W : Finset ℕ) (d : ℕ) : (spectrum W d).card ≤ 2^(W.card+d) :=
  tree_card _ _ _

private lemma tree_mem {ι : Type*} (n : ℕ) (W : Finset ℕ) (d : ℕ) (S : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ S, a i ∈ W) (hs : S.card ≤ d) (hn : W.card+d ≤ n) :
    (∑ i ∈ S, a i) ∈ sumTree n W d := by
  classical
  induction n generalizing W d S with
  | zero =>
    have emp : S = ∅ := card_eq_zero.mp (by omega)
    rw [emp,sum_empty]
    exact mem_singleton_self _
  | succ n ih =>
    rw [step_tree]
    split
    next h =>
      let w := h.1.choose
      have hw : w ∈ W := h.1.choose_spec
      by_cases pick : ∃ i ∈ S, a i = w
      · obtain ⟨i,hi,eq⟩ := pick
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨∑ j ∈ S.erase i, a j,ih W (d-1) (S.erase i)
          (fun j hj => ha _ (mem_erase.mp hj).2) ?_ ?_,?_⟩
        · have := card_erase_add_one hi
          omega
        · have := h.2
          omega
        · change w + _ = _
          rw [← eq,add_sum_erase _ _ hi]
      · apply mem_union_left
        apply ih (W.erase w) d S _ hs
        · have := card_erase_add_one hw
          omega
        · exact fun i hi => mem_erase.mpr ⟨fun e => pick ⟨i,hi,e⟩,ha i hi⟩
    next h =>
      have emp : S = ∅ := by
        by_contra ne
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
        exact h ⟨⟨_,ha _ hi⟩,(card_pos.mpr ⟨_,hi⟩).trans_le hs⟩
      simp [emp]

theorem mem_spectrum {ι : Type*} (W : Finset ℕ) (d : ℕ) (S : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ S, a i ∈ W) (hs : S.card ≤ d) : (∑ i ∈ S, a i) ∈ spectrum W d :=
  tree_mem _ W d S a ha hs le_rfl

end Rainbow.Tiers
