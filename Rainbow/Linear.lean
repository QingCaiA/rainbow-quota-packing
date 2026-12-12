import Rainbow.Price
import Rainbow.LinearSizes
import Rainbow.Gap
open Finset Filter
namespace Rainbow.Tiers

private lemma many_targets (s : Finset ℕ) (r : ℕ) :
    ∃ B ⊆ range r, r ≤ s.card + B.card ∧
      ∀ j ∈ B, ¬ Near s r ((j+1)*r) := by
  classical
  let G := (range r).filter fun j => Near s r ((j+1)*r)
  have ok (j) (hj : j ∈ G) : ∃ z ∈ s, z ≤ (j+1)*r ∧ (j+1)*r < z+r :=
    (mem_filter.mp hj).2
  choose! f hf v using ok
  have sep (i) (hi : i ∈ G) (j) (hj : j ∈ G) (ij : i < j) : f i < f j := by
    have a := Nat.mul_le_mul_right r (show i+1 ≤ j by omega)
    have b := (v j hj).2
    rw [Nat.succ_mul] at b
    exact (v i hi).1.trans_lt (a.trans_lt (by omega))
  have inj : Set.InjOn f ↑G := by
    intro i hi j hj e
    rcases lt_trichotomy i j with a|a|a
    · exact ((sep i hi j hj a).ne e).elim
    · exact a
    · exact ((sep j hj i hi a).ne e.symm).elim
  have ub : G.card ≤ s.card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_iff.mpr hf)
  refine ⟨range r \ G,sdiff_subset,?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card (show G ⊆ range r from filter_subset _ _)
    rw [card_range] at eq
    omega
  intro j hj h
  exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)

private lemma misses {n k r p C A x y : ℕ}
    (size : n = C*k) (big : 16384 ≤ r) (rk : r^4 ≤ k)
    (log : 4096*(A:ℝ)*(1+Real.log n) ≤ (k:ℝ)*r)
    (expensive : x*(16*C*p+1) ≤ n*p)
    (resid : (y:ℝ)*r ≤ 256*((↑(r^2:ℕ)):ℝ)^2 + 64*A*(1+Real.log n)) :
    8*(x+y) ≤ k := by
  have lp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have high : 16*x ≤ k := by
    rw [size] at expensive
    by_contra! more
    have xp : 0 < x := by omega
    linarith only [expensive,xp,Nat.mul_le_mul_right (C*p) more.le]
  have low : 32*y ≤ k := by
    have save : 16384*(r:ℝ)^4 ≤ (k:ℝ)*r := by
      exact_mod_cast (show 16384*r^4 ≤ k*r from
        (Nat.mul_le_mul big rk).trans_eq (Nat.mul_comm r k))
    exact_mod_cast (show 32*(y:ℝ) ≤ k by
      apply le_of_mul_le_mul_right _ lp
      push_cast at resid
      linarith only [resid,log,save])
  omega

/-- One histogram at a fixed linear order forces many distinct groups.
The number of allowed groups may be chosen after the realization. -/
theorem linear_lower (C : ℕ) (hc : 2 ≤ C) :
    ∀ᶠ k : ℕ in atTop, let n := C*k
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∃ c, Exact (n:=n) w c) ∧
        ∀ c, Exact (n:=n) w c → ∀ p, Template p c →
          Nat.log 2 k < 4*((16*C+1)*p + 2) := by
  classical
  filter_upwards [linearSizes C hc] with k info
  let r := 2^(Nat.log 2 k / 4)
  let n := C*k
  obtain ⟨m,rp,kp,hn,rk,hm,km,big,log⟩ := info
  have cap (j) (hj : j < r) : (j+1)*r ≤ r^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  have sqk : r^2 ≤ k := (Nat.pow_le_pow_right rp (by decide : 2 ≤ 4)).trans rk
  obtain ⟨w,D,t,all,levels,dj⟩ := prescribe r k n m (fun j => (j+1)*r)
    kp hn hm (fun j hj => (cap j hj).trans sqk)
  refine ⟨w,t,any_budget kp w t,?_⟩
  intro c e p a
  obtain ⟨s,small,pay⟩ := price e a (by omega) all (16*C*p)
  obtain ⟨B,sub,lim,far⟩ := many_targets s r
  have lt (i) (hi : i ∈ B) := mem_range.mp (sub hi)
  let I := B.biUnion D
  have ic : I.card = B.card*m := by
    have dis : Set.PairwiseDisjoint (↑B) D := by
      intro i hi j hj ne
      rcases lt_or_gt_of_ne ne with jj|ii
      · exact dj i j jj (lt j hj)
      · exact (dj j i ii (lt i hi)).symm
    rw [show I = B.biUnion D from rfl,card_biUnion dis]
    exact sum_const_nat (fun i hi => (levels i (lt i hi)).1)
  have target (i) (hi : i ∈ I) : w i ≤ r^2 ∧ ¬ Near s r (w i) := by
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    rw [(levels j (lt j hj)).2 i hij]
    exact ⟨cap j (lt j hj),far j hj⟩
  obtain ⟨x,y,ix,expensive,resid⟩ := pay I r (r^2) (Nat.one_le_pow _ _ rp)
    (fun i h => (target i h).1) (fun i h => (target i h).2)
  have bound := misses (show n = C*k from rfl) big rk log expensive resid
  have mp : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega,mul_zero,mul_zero] at km
    omega
  change k ≤ 4*(r*m) at km
  have large : r ≤ 2*s.card := by
    apply le_of_mul_le_mul_right _ mp
    linarith only [km,bound,ix,ic,Nat.mul_le_mul_right m lim]
  have comp : 2^(Nat.log 2 k / 4) ≤ 2^((16*C+1)*p+1) := by
    rw [pow_succ',add_mul,one_mul,mul_assoc,add_comm (16*(C*p)),← mul_assoc 16 C p]
    exact large.trans (Nat.mul_le_mul_left _ small)
  have strict : Nat.log 2 k / 4 ≤ (16*C+1)*p+1 := by
    apply le_of_not_gt
    intro bad
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) bad)) comp
  omega

/-- The least number of common column types needed to cover every
histogram at n = Ck is logarithmic for any fixed integer C ≥ 640. -/
def AtOrder (k n p : ℕ) : Prop :=
  ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c, Exact (n:=n) w c ∧ Template p c

theorem linear_order (C : ℕ) (hc : 640 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, IsLeast {q | AtOrder k (C*k) q} p ∧
      Nat.log 2 k < 4*((16*C+1)*p + 2) ∧ p ≤ Nat.log 64 k + 1 := by
  classical
  filter_upwards [linear_lower C (by omega), eventually_ge_atTop 4096] with k lo hk
  have hi : AtOrder k (C*k) (Nat.log 64 k + 1) :=
    linear hk _ (Nat.mul_le_mul_right _ hc)
  have ex : ∃ q, AtOrder k (C*k) q := ⟨_,hi⟩
  refine ⟨_,Nat.isLeast_find ex,?_,Nat.find_min' ex hi⟩
  obtain ⟨w,s,_,bad⟩ := lo
  obtain ⟨c,e,a⟩ := Nat.find_spec ex w s
  exact bad c e _ a

end Rainbow.Tiers
