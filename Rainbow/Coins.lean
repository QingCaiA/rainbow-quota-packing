import Rainbow.UpperCuts
import Mathlib.Data.Finset.Max

/-! The exact cost of assigning an arbitrary family of indivisible payments. -/

open Finset
namespace Rainbow.Tiers

variable {ι : Type*} {k : ℕ}

/-- Each indexed payment must be assigned in full to one of k accounts. -/
def UniversalPayments (k : ℕ) (S : Finset ι) (w : ι → ℕ) : Prop :=
  ∀ e : Fin k → ℕ, (∑ i, e i) = ∑ x ∈ S, w x →
    ∃ f : ι → Fin k, ∀ i, (∑ x ∈ S, if f x = i then w x else 0) = e i

private lemma bounded_demands (I : Finset (Fin k)) (b m : ℕ) (fit : m ≤ I.card*b) :
    ∃ d : Fin k → ℕ, (∑ i ∈ I, d i) = m ∧ ∀ i ∈ I, d i ≤ b := by
  induction I using Finset.induction_on generalizing m with
  | empty =>
    simp only [card_empty,zero_mul,nonpos_iff_eq_zero] at fit
    exact ⟨fun _ => 0,by simp [fit]⟩
  | @insert i I hi ih =>
    rw [card_insert_of_not_mem hi,Nat.succ_mul] at fit
    obtain ⟨d,tot,small⟩ := ih (m-b) (by omega)
    refine ⟨fun j => if j = i then min m b else d j,?_,?_⟩
    · rw [sum_insert hi,if_pos rfl]
      have eq : (∑ j ∈ I, if j = i then min m b else d j) = ∑ j ∈ I, d j :=
        sum_congr rfl fun j hj => if_neg (ne_of_mem_of_not_mem hj hi)
      rw [eq,tot]
      omega
    intro j hj
    change (if j = i then min m b else d j) ≤ b
    split
    · exact min_le_right _ _
    · exact small _ ((mem_insert.mp hj).resolve_left (by assumption))

private lemma enough [DecidableEq ι] {S : Finset ι} {w : ι → ℕ} {x : ι} (hx : x ∈ S) :
    (∑ y ∈ S with w y < w x, w y) + w x ≤ ∑ y ∈ S, w y := by
  rw [← sum_erase_add _ _ hx]
  apply Nat.add_le_add_right
  apply sum_le_sum_of_subset
  intro y hy
  obtain ⟨hs,lt⟩ := mem_filter.mp hy
  exact mem_erase.mpr ⟨fun e => (lt_irrefl _ (e ▸ lt)),hs⟩

/-- For every occurring value t the smaller payments must cover k−1
accounts of capacity t−1. These inequalities also suffice, with no loss. -/
theorem exact_cost (hk : 1 ≤ k) (S : Finset ι) (w : ι → ℕ) (pos : ∀ x ∈ S, 1 ≤ w x) :
    UniversalPayments k S w ↔
      ∀ x ∈ S, (k-1)*(w x-1) ≤ ∑ y ∈ S with w y < w x, w y := by
  classical
  constructor
  · intro all x hx
    by_contra! fail
    let a : Fin k := ⟨0,hk⟩
    let I := univ.erase a
    let m := (∑ y ∈ S with w y < w x, w y) + 1
    have room : m ≤ ∑ y ∈ S, w y :=
      (Nat.add_le_add_left (pos x hx) _).trans (enough hx)
    have size : I.card = k-1 := by
      unfold I
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    obtain ⟨d,tot,small⟩ := bounded_demands I (w x-1) m (by rw [size]; exact fail)
    let e := fun i => if i = a then (∑ y ∈ S, w y) - m else d i
    have same (i) (hi : i ∈ I) : e i = d i := if_neg (mem_erase.mp hi).1
    have sub : (∑ i ∈ I, e i) = m := (sum_congr rfl same).trans tot
    have eq : (∑ i, e i) = ∑ y ∈ S, w y := by
      rw [← sum_erase_add _ _ (mem_univ a),sub]
      exact Nat.add_sub_of_le room
    obtain ⟨f,paid⟩ := all e eq
    have forced (y) (hy : y ∈ S) (hi : f y ∈ I) : w y < w x := by
      have le : w y ≤ e (f y) := by
        rw [← paid]
        have h := single_le_sum (s := S) (f := fun z => if f z = f y then w z else 0)
          (fun _ _ => Nat.zero_le _) hy
        simpa only [if_pos rfl] using h
      rw [same _ hi] at le
      have := small _ hi
      have := pos x hx
      omega
    have low : m ≤ ∑ y ∈ S with w y < w x, w y := by
      rw [← sub]
      simp_rw [← paid]
      rw [sum_comm,sum_filter]
      apply sum_le_sum
      intro y hy
      rw [sum_ite_eq]
      by_cases hi : f y ∈ I
      · rw [if_pos hi,if_pos (forced _ hy hi)]
      · rw [if_neg hi]
        exact Nat.zero_le _
    exact Nat.not_succ_le_self _ low
  intro costs
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro e tot
    rcases S.eq_empty_or_nonempty with rfl|ne
    · refine ⟨fun _ => ⟨0,hk⟩,fun i => ?_⟩
      have h := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [tot,sum_empty] at h
      rw [sum_empty]
      exact (Nat.zero_le _).antisymm h
    obtain ⟨x,hx,big⟩ := exists_max_image S w ne
    have hi : k*(w x-1) < ∑ i, e i := by
      have split : k*(w x-1) = (k-1)*(w x-1) + (w x-1) := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
      rw [split,tot]
      exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (costs _ hx)
        (Nat.sub_lt (pos _ hx) (by decide))) (enough hx)
    obtain ⟨i,fit⟩ := Cuts.afford hi
    have pay : w x ≤ e i := by omega
    have next (y) (hy : y ∈ S.erase x) :
        (k-1)*(w y-1) ≤ ∑ z ∈ S.erase x with w z < w y, w z := by
      refine (costs y (mem_erase.mp hy).2).trans (sum_le_sum_of_subset ?_)
      intro z hz
      obtain ⟨hs,lt⟩ := mem_filter.mp hz
      have zx : z ≠ x := by
        rintro rfl
        exact (not_lt_of_ge (big y (mem_erase.mp hy).2)) lt
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨zx,hs⟩,lt⟩
    have remain : (∑ j, Cuts.spend e i (w x) j) = ∑ z ∈ S.erase x, w z := by
      have := Cuts.spent pay
      rw [tot,← sum_erase_add _ _ hx] at this
      exact Nat.add_right_cancel this
    obtain ⟨f,paid⟩ := ih (S.erase x) (erase_ssubset hx)
      (fun y hy => pos y (mem_erase.mp hy).2) next _ remain
    refine ⟨fun y => if y = x then i else f y,fun j => ?_⟩
    rw [← sum_erase_add _ _ hx]
    have eq : (∑ y ∈ S.erase x, if (if y = x then i else f y) = j then w y else 0) =
        ∑ y ∈ S.erase x, if f y = j then w y else 0 :=
      sum_congr rfl fun y hy => by rw [if_neg (mem_erase.mp hy).1]
    simp only [if_pos rfl,if_true,eq,paid]
    simpa only [eq_comm (a := i) (b := j)] using Cuts.refund pay j

end Rainbow.Tiers
