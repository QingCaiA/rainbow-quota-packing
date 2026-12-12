import Rainbow.Spectrum
import Rainbow.Histogram

open Finset
namespace Rainbow.Tiers

def Near (s : Finset ℕ) (r w : ℕ) : Prop := ∃ z ∈ s, z ≤ w ∧ w < z+r

variable {k n p A : ℕ} {c : Fin n → Fin n → Fin k} {w : Fin k → ℕ}

/-- All palettes are tested against the same small set of crossing totals. -/
theorem price (h : Exact w c) (ok : Template p c) (n0 : 1 ≤ n)
    (caps : ∀ i, w i ≤ A) (d : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ 2^(p+d) ∧
      ∀ (D : Finset (Fin k)) (r a : ℕ), 1 ≤ a → (∀ i ∈ D, w i ≤ a) →
        (∀ i ∈ D, ¬ Near s r (w i)) →
        ∃ x y : ℕ, D.card = x+y ∧ x*(d+1) ≤ n*p ∧
          (y:ℝ)*r ≤ 256*(a:ℝ)^2 + 64*A*(1+Real.log n) := by
  classical
  obtain ⟨X,Y,W,J,f,b,dis,whole,nx,ny,pw,pj,wb,read⟩ := histogram ok
  refine ⟨spectrum W d,(spectrum_card W d).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right pw d)),?_⟩
  intro D r a ap limit bad
  let S := fun i => J.filter fun z => f z = i
  let B := D.filter fun i => d < (S i).card
  let T := D \ B
  have bd : B ⊆ D := filter_subset _ _
  refine ⟨B.card,T.card,by unfold T;rw [card_sdiff bd];have := card_le_card bd;omega,?_,?_⟩
  · calc
      _ = ∑ _ ∈ B, (d+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ B, (S i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ = (J.filter fun z => f z ∈ B).card := sum_card_fiberwise_eq_card_filter J B f
      _ ≤ n*p := (card_filter_le _ _).trans pj
  have count (i) (hi : i ∈ T) :
      2*r ≤ mass c X {i} + mass c Y {i} := by
    obtain ⟨a1,a2⟩ := mem_sdiff.mp hi
    have short : (S i).card ≤ d :=
      le_of_not_gt fun g => a2 (mem_filter.mpr ⟨a1,g⟩)
    have mem : (rect c X Y {i}).card ∈ spectrum W d := by
      rw [read]
      exact mem_spectrum W d (S i) b (fun z hz => wb z (mem_filter.mp hz).1) short
    have eq := split_mass h.1 dis {i}
    rw [whole,h.2] at eq
    have miss := bad i a1
    by_contra! lt
    exact miss ⟨_,mem,by omega,by omega⟩
  have low := sum_le_sum count
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mass_sum,← mass_sum] at low
  have cost (U : Finset (Fin n)) (no : ¬ RingIn c U ∅ 3) :
      (mass c U T:ℝ) ≤ 256*(a:ℝ)^2 + 64*A*(1+Real.log n) := by
    have cap (i) : mass c U {i} ≤ 2*A :=
      (mass_mono (subset_univ U) Subset.rfl).trans
        ((h.2 i).le.trans (Nat.mul_le_mul_left 2 (caps i)))
    have tiny (i) (hi : i ∈ T) : mass c U {i} ≤ 2*a :=
      (mass_mono (subset_univ U) Subset.rfl).trans
        ((h.2 i).le.trans (Nat.mul_le_mul_left 2 (limit _ (mem_sdiff.mp hi).1)))
    have le : U.card ≤ n := by simpa using card_le_univ U
    have lg : Real.log U.card ≤ Real.log n := by
      by_cases z : U.card = 0
      · rw [z,Nat.cast_zero,Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast n0)
      exact Real.log_le_log (by positivity) (by exact_mod_cast le)
    exact (inside h.1 no cap tiny ap).trans (by gcongr)
  have cast : (T.card:ℝ)*(2*r) ≤ mass c X T + (mass c Y T:ℝ) := by exact_mod_cast low
  linarith only [cast,cost X nx,cost Y ny]

end Rainbow.Tiers
