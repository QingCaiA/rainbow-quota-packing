import Rainbow
open Finset
namespace Rainbow.Tiers

/-- The small-total exception in a truncated prefix test. -/
theorem boundary (k : ℕ) (hk : 5 ≤ k) :
    ∃ w : ℕ → ℕ, (∀ i ∈ range k, 1 ≤ w i) ∧
      (∑ i ∈ range k, w i) = k+2 ∧
      (∀ t : ℕ, (k-1)*t ≤ k+2 → (k-1)*t ≤ ∑ i ∈ range k with w i ≤ t, w i) ∧
      ¬ UniversalPayments k (range k) w := by
  let w : ℕ → ℕ := fun i => if i = k-1 then 3 else 1
  have ones : (∑ i ∈ range (k-1), w i) = k-1 := by
    have eq : (∑ i ∈ range (k-1), w i) = ∑ _ ∈ range (k-1), 1 :=
      sum_congr rfl fun i hi => if_neg (ne_of_lt (mem_range.mp hi))
    simp [eq]
  have endval : w (k-1) = 3 := if_pos rfl
  have pos (i) (_ : i ∈ range k) : 1 ≤ w i := by unfold w;split <;> decide
  have small : (range k).filter (fun i => w i < 3) = range (k-1) := by
    ext i
    simp only [mem_filter,mem_range,w]
    split <;> omega
  refine ⟨w,pos,?_,?_,?_⟩
  · have s := sum_range_succ w (k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega),ones,endval] at s
    omega
  · intro t cap
    by_cases z : t = 0
    · simp [z]
    have v : t = 1 := by
      by_contra! ne
      have := Nat.mul_le_mul_left (k-1) (show 2 ≤ t by omega)
      omega
    subst t
    rw [mul_one]
    refine ones.ge.trans ?_ -- the prefix uses only the unit payments
    apply sum_le_sum_of_subset
    intro i hi
    have lt := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [w,ne_of_lt lt]⟩
  intro good
  have h := (exact_cost (by omega : 1 ≤ k) (range k) w pos).mp good (k-1)
    (mem_range.mpr (by omega))
  rw [endval,small,ones] at h
  omega

end Rainbow.Tiers
