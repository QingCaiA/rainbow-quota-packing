import Rainbow.Charge

open Finset
namespace Rainbow.Tiers

/-- Keep the row and label as separate indices even for equal widths.
Each crossing edge belongs to exactly one of these indexed packets. -/
theorem histogram {k n p : ℕ} {c : Fin n → Fin n → Fin k} (h : Template p c) :
    ∃ (X Y : Finset (Fin n)) (W : Finset ℕ) (J : Finset (Fin n × ℕ))
      (f : Fin n × ℕ → Fin k) (a : Fin n × ℕ → ℕ),
      Disjoint X Y ∧ X ∪ Y = univ ∧ ¬ RingIn c X ∅ 3 ∧ ¬ RingIn c Y ∅ 3 ∧
      W.card ≤ p ∧ J.card ≤ n*p ∧ (∀ z ∈ J, a z ∈ W) ∧
      ∀ i, (rect c X Y {i}).card = ∑ z ∈ J with f z = i, a z := by
  obtain ⟨Y,label,hp,row,yn,xn⟩ := h
  let X := univ \ Y
  let I := Y.image label
  let T := fun j => Y.filter fun y => label y = j
  let width := fun j => (T j).card
  have dis : Disjoint X Y := sdiff_disjoint
  have pick (x : Fin n) (j : ℕ) : ∃ y : Fin n, j ∈ I → y ∈ Y ∧ label y = j := by
    by_cases hj : j ∈ I
    · obtain ⟨y,hy,eq⟩ := mem_image.mp hj
      exact ⟨y,fun _ => ⟨hy,eq⟩⟩
    exact ⟨x,fun e => (hj e).elim⟩
  choose rep chosen using pick
  let f := fun z : Fin n × ℕ => c z.1 (rep z.1 z.2)
  let a := fun z : Fin n × ℕ => width z.2
  refine ⟨X,Y,I.image width,X ×ˢ I,f,a,dis,sdiff_union_of_subset (subset_univ Y),
    xn 3 le_rfl,yn 3 le_rfl,card_image_le.trans hp,?_,?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul (by simpa using card_le_univ X) hp
  · exact fun z hz => mem_image_of_mem width (mem_product.mp hz).2
  intro i
  rw [rect_rows dis,sum_filter,sum_product]
  apply sum_congr rfl
  intro x hx
  have maps : (nbr c Y {i} x).toSet.MapsTo label I :=
    fun _ hy => mem_image_of_mem label (mem_nbr.mp hy).1
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro j hj
  obtain ⟨inY,lab⟩ := chosen x j hj
  have uniform (y) (hy : y ∈ Y) (eq : label y = j) : c x y = f (x,j) :=
    row x (mem_sdiff.mp hx).2 y hy _ inY (eq.trans lab.symm)
  have fiber : ((nbr c Y {i} x).filter fun y => label y = j) =
      if f (x,j) = i then T j else ∅ := by
    ext y
    by_cases hy : y ∈ Y
    · by_cases eq : label y = j
      · have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
        by_cases hit : f (x,j) = i <;> simp [T,hy,eq,ne,uniform y hy eq,hit]
      by_cases hit : f (x,j) = i <;> simp [T,eq,hit]
    by_cases hit : f (x,j) = i <;> simp [T,hy,hit]
  rw [fiber]
  by_cases hit : f (x,j) = i <;> simp [hit,a,width]

end Rainbow.Tiers
