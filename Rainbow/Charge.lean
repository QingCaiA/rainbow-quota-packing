import Rainbow.Cover

open Finset
namespace Rainbow.Tiers
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {X Y S : Finset V} {c : V → V → C} {F : Finset (Finset (V × V))}
  {E : Finset (V × V)} {a b A m n : ℕ} {D : Finset C}

/-- Transfer a pair of internal estimates, in any host and for any palette.
The estimates may themselves depend on the colouring. -/
theorem interval_cost (sym : ∀ x y, c x y = c y x) (dis : Disjoint X Y)
    (cv : Cover c X Y F E) (caps : ∀ i ∈ D, mass c (X ∪ Y) {i} ≤ 2*a)
    (b : ℕ) :
    mass c (X ∪ Y) D ≤ mass c X D + mass c Y D +
      2*(E.card + F.card*b + band F b a) := by
  have cap (i) (hi : i ∈ D) : (rect c X Y {i}).card ≤ a := by
    have h := caps i hi
    rw [split_mass sym dis] at h
    omega
  rw [split_mass sym dis]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (cross_cost cv cap b)) _

omit [DecidableEq V] in
private lemma log_size (h : S.card ≤ n) (hn : 1 ≤ n) : Real.log S.card ≤ Real.log n := by
  by_cases e : S.card = 0
  · rw [e,Nat.cast_zero,Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hn)
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- The lower bound on the volume required *in each band*.
The exceptional edges are counted in one orientation only. -/
theorem volume (sym : ∀ x y, c x y = c y x) (dis : Disjoint X Y)
    (cv : Cover c X Y F E) (xn : ¬ RingIn c X ∅ 3) (yn : ¬ RingIn c Y ∅ 3)
    (all : ∀ i, mass c (X ∪ Y) {i} ≤ 2*A)
    (caps : ∀ i ∈ D, mass c (X ∪ Y) {i} ≤ 2*a)
    {δ : ℕ} (many : 2*(m*a) ≤ mass c (X ∪ Y) D + 2*δ)
    (np : 1 ≤ n) (sz : (X ∪ Y).card ≤ n)
    (ap : 1 ≤ a) (small : 2048*a ≤ m) (room : 8*F.card*b ≤ m*a)
    (logs : 1024*(A:ℝ)*(1+Real.log n) ≤ (m:ℝ)*a) :
    m*a ≤ 2*(E.card + band F b a + δ) := by
  have internal (S : Finset V) (sub : S ⊆ X ∪ Y) (bad : ¬ RingIn c S ∅ 3) :
      4 * mass c S D ≤ m*a := by
    have h := inside sym bad (fun i => (mass_mono sub Subset.rfl).trans (all i))
      (fun i hi => (mass_mono sub Subset.rfl).trans (caps i hi)) ap
    have lg := log_size ((card_le_card sub).trans sz) np
    have x : 2048*(a:ℝ) ≤ m := by exact_mod_cast small
    have v : 4 * (mass c S D : ℝ) ≤ (m:ℝ)*a := by
      linarith only [h,logs,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg A),
        mul_le_mul_of_nonneg_right x (Nat.cast_nonneg a),show (0:ℝ) ≤ (m:ℝ)*a by positivity]
    exact_mod_cast v
  linarith only [many,internal X subset_union_left xn,internal Y subset_union_right yn,
    interval_cost sym dis cv caps b,room,Nat.zero_le (m*a)]

/-- When each band is funded, one width must be present in each.
Arbitrary disjoint half-open intervals are allowed. -/
theorem widths {α ι : Type*} (F : Finset (Finset α)) (I : Finset ι)
    (low high : ι → ℕ)
    (separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → high i ≤ low j ∨ high j ≤ low i)
    (funded : ∀ i ∈ I, 0 < band F (low i) (high i)) :
    I.card ≤ (F.image card).card := by
  classical
  have witness (i) (hi : i ∈ I) :
      ∃ d ∈ F.image card, low i < d ∧ d ≤ high i := by
    have h := funded i hi
    let B := F.filter fun Z => low i < Z.card ∧ Z.card ≤ high i
    change 0 < ∑ Z ∈ B, Z.card at h
    obtain ⟨Z,hZ⟩ : B.Nonempty := by
      apply Classical.byContradiction
      intro e
      rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at h
      exact (lt_irrefl 0) h
    obtain ⟨sub,eq⟩ := mem_filter.mp hZ
    exact ⟨_,mem_image_of_mem _ sub,eq⟩
  choose! f hf r using witness
  have inj : Set.InjOn f ↑I := by
    intro i hi j hj eq
    apply Classical.byContradiction
    intro ne
    have u := r i hi
    have v := r j hj
    rcases separate i hi j hj ne with e|e <;> omega
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_subset_iff.mpr hf)

end Rainbow.Tiers
