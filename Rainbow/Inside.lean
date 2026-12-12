import Rainbow.Star
import Rainbow.Harmonic

/-! The internal cost of a palette in a Gallai subgraph. The star
charge adapts the argument of Rainbow.ChainRate.cheap_end in
rainbow-cactus-chains, c63e5d4c37aa4b33aa83ae88769b9818a56e77d0.
No comparison between the two caps is required. -/

open Finset
namespace Rainbow.Tiers
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {D : Finset C} {A a : ℕ}

private lemma third (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S ∅ 3)
    {v y z : V} (vs : v ∈ S) (ys : y ∈ S) (zs : z ∈ S)
    (vy : v ≠ y) (vz : v ≠ z) (zy : z ≠ y)
    (d : c v z ≠ c v y) (e : c y z ≠ c v y) : c y z = c v z := by
  by_contra f
  apply bad
  have p := (Trail.start c (∅ : Finset C) zs).step vs
    (by simp [verts,vz]) (by simp) (by simp [links])
  have q := p.step ys (by rw [verts_snoc]; simp [verts,vy.symm,zy.symm]) (by simp)
    (by rw [snoc_last, links_snoc]; simp [links, sym z v, Ne.symm d])
  apply q.close (by simp)
  rw [snoc_last, snoc_old _ _ (Nat.zero_le _), snoc_old _ _ (Nat.zero_le _),
    links_snoc, links_snoc, snoc_last]
  simp [links, sym z v, e, f]

/-- A triangle-free-in-the-rainbow-sense host needs only the true
small-colour cap and the global cap in this estimate. -/
theorem inside (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S ∅ 3)
    (all : ∀ i, mass c S {i} ≤ 2*A) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (ap : 1 ≤ a) :
    (mass c S D : ℝ) ≤ 256*(a:ℝ)^2 + 64*A*(1+Real.log S.card) := by
  refine le_trans (harmonic sym S D (16*a) (32*A) ?_) (by push_cast; exact le_of_eq (by ring))
  intro T ts big
  have no : ¬ RingIn c T ∅ 3 := fun r => bad (r.mono ts)
  obtain ⟨v,hv,i,_,star⟩ := big_star (s := T.card/8) (t := 0)
    sym no le_rfl Subset.rfl (fun _ _ => by simp [nbr]) (by norm_num; omega)
  refine ⟨v,hv,?_⟩
  let R := nbr c T {i} v
  let N := nbr c T D v
  have ni : i ∉ D := by
    intro hi
    have small : (nbr c T {i} v).card ≤ a :=
      (card_le_card (filter_subset_filter _ ts)).trans (degree_bound sym (ts hv) (tiny _ hi))
    omega
  have per (y) (hy : y ∈ N) :
      R.card ≤ (nbr c S {c v y} y).card + (nbr c S {i} y).card := by
    obtain ⟨yt,vy,dy⟩ := mem_nbr.mp hy
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨zt,vz,zi⟩ := mem_nbr.mp hz
    have d : c v z ≠ c v y := fun e => ni ((e.symm.trans (mem_singleton.mp zi)) ▸ dy)
    have zy : z ≠ y := fun e => d (congrArg (c v) e)
    by_cases same : c y z = c v y
    · exact mem_union_left _ (mem_nbr.mpr ⟨ts zt,zy.symm,mem_singleton.mpr same⟩)
    have eq := third sym no hv yt zt vy vz zy d same
    exact mem_union_right _ (mem_nbr.mpr ⟨ts zt,zy.symm,mem_singleton.mpr
      (eq.trans (mem_singleton.mp zi))⟩)
  have cnt := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cnt
  have small : (∑ y ∈ N, (nbr c S {c v y} y).card) ≤ N.card*a := by
    rw [← sum_const_nat (s := N) (f := fun _ => a) (fun _ _ => rfl)]
    exact sum_le_sum fun _ hy =>
      degree_bound sym (ts (mem_nbr.mp hy).1) (tiny _ (mem_nbr.mp hy).2.2)
  have cost : (∑ y ∈ N, (nbr c S {i} y).card) ≤ 2*A := by
    apply le_trans (sum_le_sum_of_subset (show N ⊆ S from (filter_subset _ _).trans ts))
    rw [← mass_rows]
    exact all i
  change T.card/8 < R.card at star
  change T.card*N.card ≤ 32*A
  linarith only [cnt,small,cost,Nat.mul_le_mul_left N.card (show T.card + 16*a ≤ 16*R.card by omega)]

end Rainbow.Tiers
