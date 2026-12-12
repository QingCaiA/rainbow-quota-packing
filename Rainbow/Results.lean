import Rainbow.Upper
import Rainbow.Lower

open Filter Finset
namespace Rainbow.Tiers

/-- A property of a colouring. It may depend on both natural parameters. -/
abbrev Property := ∀ {n k : ℕ}, (Fin n → Fin n → Fin k) → Prop

def Starting (P : Property) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Exact w c ∧ P c

def Between (p : ℕ) (P : Property) : Prop :=
  ∀ {n k : ℕ} (c : Fin n → Fin n → Fin k),
    (Template p c → P c) ∧ (P c → Relaxed p (allowance k n) c)

/-- The constants and the start of the eventual range are uniform even
over all the intermediate properties. -/
theorem classification (p : ℕ) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ ∀ᶠ k : ℕ in atTop,
    ∀ P : Property, Between p P → ∃ N : ℕ, IsLeast {m | Starting P k m} N ∧
        scale p k / L < N ∧ (N:ℝ) ≤ M * scale p k := by
  classical
  obtain ⟨L,l,lo⟩ := lower p
  obtain ⟨M,m,up⟩ := upper p
  refine ⟨L,M,l,m,?_⟩
  filter_upwards [lo,up] with k a b
  intro P h
  obtain ⟨u,bound,univ⟩ := b
  have high : Starting P k u := by
    intro n hn w hw
    obtain ⟨c,e,hc⟩ := univ n hn w hw
    exact ⟨c,e,(h c).1 hc⟩
  have ex : ∃ N, Starting P k N := ⟨_,high⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,(Nat.cast_le.mpr (Nat.find_min' ex high)).trans bound⟩
  have hs : 0 ≤ scale p k := by unfold scale gauge;positivity
  apply (Nat.floor_lt (by positivity : 0 ≤ scale p k/L)).mp
  by_contra! bad
  obtain ⟨w,t,_,no⟩ := a
  obtain ⟨c,e,hc⟩ := Nat.find_spec ex _ bad w t
  exact no c e ((h c).2 hc)

theorem template_order (p : ℕ) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ ∀ᶠ k : ℕ in atTop,
      ∃ N : ℕ, IsLeast {m | Universal p k m} N ∧
        scale p k / L < N ∧ (N:ℝ) ≤ M * scale p k := by
  obtain ⟨L,M,l,m,ev⟩ := classification p
  refine ⟨L,M,l,m,?_⟩
  filter_upwards [ev] with k h
  exact h (fun c => Template p c) (fun _ => ⟨id,fun a => a.relax _⟩)

theorem relaxed_order (p : ℕ) :
    ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ ∀ᶠ k : ℕ in atTop,
      ∃ N : ℕ, IsLeast {m | Starting (fun {n k} c => Relaxed p (allowance k n) c) k m} N ∧
        scale p k / L < N ∧ (N:ℝ) ≤ M * scale p k := by
  obtain ⟨L,M,l,m,ev⟩ := classification p
  refine ⟨L,M,l,m,?_⟩
  filter_upwards [ev] with k h
  exact h (fun {n k} c => Relaxed p (allowance k n) c) (fun _ => ⟨fun a => a.relax _,id⟩)

end Rainbow.Tiers
