import Rainbow.Template
import Rainbow.Inside

/-! The lower bound makes no use of the shape of a packet.
All cross edges have their first endpoint in X. -/
open Finset
namespace Rainbow.Tiers
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {X Y : Finset V} {c : V → V → C} {F : Finset (Finset (V × V))}
  {E : Finset (V × V)} {a b : ℕ} {D : Finset C}

def Cover (c : V → V → C) (X Y : Finset V)
    (F : Finset (Finset (V × V))) (E : Finset (V × V)) : Prop :=
  (X ×ˢ Y) ⊆ E ∪ F.biUnion id ∧ ∀ Z ∈ F, Z ⊆ X ×ˢ Y ∧
    ∀ e ∈ Z, ∀ d ∈ Z, c e.1 e.2 = c d.1 d.2

noncomputable def band {α : Type*} (F : Finset (Finset α)) (b a : ℕ) : ℕ :=
  ∑ Z ∈ F with b < Z.card ∧ Z.card ≤ a, Z.card

noncomputable def rect (c : V → V → C) (X Y : Finset V) (D : Finset C) :=
  (X ×ˢ Y).filter fun e => c e.1 e.2 ∈ D

theorem rect_rows (dis : Disjoint X Y) (c : V → V → C) (D : Finset C) :
    (rect c X Y D).card = ∑ x ∈ X, (nbr c Y D x).card := by
  simp only [rect,nbr,card_filter,sum_product]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  have ne : x ≠ y := fun eq => disjoint_left.mp dis hx (eq.symm ▸ hy)
  simp [ne]

theorem split_mass (sym : ∀ x y, c x y = c y x) (dis : Disjoint X Y) (D : Finset C) :
    mass c (X ∪ Y) D = mass c X D + mass c Y D + 2*(rect c X Y D).card := by
  have swap : (rect c Y X D).card = (rect c X Y D).card := by
    simp only [rect,card_filter,sum_product]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sym y x]
  have step (U T : Finset V) (d : Disjoint U T) :
      (∑ x ∈ U, (nbr c (U ∪ T) D x).card) = mass c U D + (rect c U T D).card := by
    rw [mass_rows,rect_rows d,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [nbr,filter_union,card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) d)]
    rfl
  rw [mass_rows,sum_union dis,step X Y dis,union_comm X Y,step Y X dis.symm,swap]
  omega

/-- No assumptions about the form, the intersections, or the number of
different sizes of the monochromatic sets. -/
theorem cross_cost (cv : Cover c X Y F E)
    (caps : ∀ i ∈ D, (rect c X Y {i}).card ≤ a) (b : ℕ) :
    (rect c X Y D).card ≤ E.card + F.card*b + band F b a := by
  classical
  let G := F.filter fun Z => Z.card ≤ a
  have sub : rect c X Y D ⊆ E ∪ G.biUnion id := by
    intro e he
    obtain ⟨xy,ed⟩ := mem_filter.mp he
    rcases mem_union.mp (cv.1 xy) with h|h
    · exact mem_union_left _ h
    obtain ⟨Z,hz,ez⟩ := mem_biUnion.mp h
    have info := cv.2 Z hz
    have z : Z ⊆ rect c X Y {c e.1 e.2} := fun d hd =>
      mem_filter.mpr ⟨info.1 hd,mem_singleton.mpr (info.2 d hd e ez)⟩
    have small := (card_le_card z).trans (caps _ ed)
    exact mem_union_right _ (mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨hz,small⟩,ez⟩)
  have cnt : (G.biUnion id).card ≤ ∑ Z ∈ G, Z.card := card_biUnion_le
  have sum : (∑ Z ∈ G, Z.card) ≤ F.card*b + band F b a := by
    unfold G band
    rw [sum_filter,sum_filter,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun z _ => by split_ifs <;> omega
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

variable [Fintype V]

/-- Even arbitrary monochromatic subsets of the crossing edges are allowed.
The two sides need only avoid rainbow triangles. -/
def Relaxed (p e : ℕ) (c : V → V → C) : Prop :=
  ∃ (X Y : Finset V) (F : Finset (Finset (V × V))) (E : Finset (V × V)),
    Disjoint X Y ∧ ¬ RingIn c X ∅ 3 ∧ ¬ RingIn c Y ∅ 3 ∧
    Cover c X Y F E ∧ F.card ≤ p*Fintype.card V ∧
    (F.image card).card ≤ p ∧ E.card + (univ \ (X ∪ Y)).card * Fintype.card V ≤ e

omit [DecidableEq C] in
theorem Template.relax {p : ℕ} (h : Template p c) (e : ℕ) : Relaxed p e c := by
  obtain ⟨Y,f,hp,rows,y,x⟩ := h
  let X := univ \ Y
  let I := Y.image f
  let T := fun i => Y.filter fun y => f y = i
  let P := fun d : V × ℕ => ({d.1} : Finset V) ×ˢ T d.2
  let F := (X ×ˢ I).image P
  have whole : X ∪ Y = univ := sdiff_union_of_subset (subset_univ Y)
  refine ⟨X,Y,F,∅,sdiff_disjoint,x 3 le_rfl,y 3 le_rfl,⟨?_,?_⟩,?_,?_,by simp [whole]⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    have mem : P (u,f v) ∈ F := mem_image_of_mem _ (mem_product.mpr ⟨a,mem_image_of_mem _ b⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem,by simp [P,T,b]⟩)
  · intro Z h
    obtain ⟨⟨u,i⟩,hi,rfl⟩ := mem_image.mp h
    have hu := mem_sdiff.mp (mem_product.mp hi).1
    refine ⟨product_subset_product (singleton_subset_iff.mpr (mem_product.mp hi).1)
      (filter_subset _ _),?_⟩
    rintro ⟨v,s⟩ hv ⟨w,t⟩ hw
    simp only [P,T,mem_product,mem_singleton,mem_filter] at hv hw
    rw [hv.1,hw.1]
    exact rows u hu.2 s hv.2.1 t hw.2.1 (hv.2.2.trans hw.2.2.symm)
  · refine card_image_le.trans ?_
    rw [card_product,mul_comm]
    exact Nat.mul_le_mul hp (card_le_univ X)
  · have sub : F.image card ⊆ I.image (fun i => (T i).card) := by
      intro z hz
      obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨u,i⟩,m,rfl⟩ := mem_image.mp hZ
      exact mem_image.mpr ⟨i,(mem_product.mp m).2,by simp [P]⟩
    exact (card_le_card sub).trans (card_image_le.trans hp)

end Rainbow.Tiers
