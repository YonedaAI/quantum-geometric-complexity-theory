module

public import QGCT.Masking.QueryLeadingMinterm

/-!
# Exact local cost of certifying a property

Let R reject the all-zero and all-one strings and fix an accepted
x. Among arbitrary subproperties still accepting x, the least
maximum submodular price and the least gate count are both the
certificate complexity of R at x. One predicate attains both.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.QueryComplexity
open QGCT.Moments QGCT.Batch QGCT.Voting QGCT.Gap.Slices.Support
open scoped Classical

namespace Coherent.Table

variable {n N s q : ℕ} {R T : BooleanFunction N} {x : BitString N}

def Refines (R T : BooleanFunction N) (x : BitString N) :=
  T x = true ∧ ∀ y, T y = true → R y = true

theorem Refines.price (h : Refines R T x) (ht : R ⊤ = false) :
    (certificateComplexityAt R x:ℝ) ≤ maximumPrice {T} := by
  have ht' : T ⊤ = false := Bool.eq_false_iff.mpr fun hT => by
    simpa [ht] using h.2 _ hT
  have hc : IsCertificate R x (support T) := by
    intro y hy
    have he : T y = T x := Binary.semantic_support T hy
    exact (h.2 y (he.trans h.1)).trans (h.2 x h.1).symm
  exact (Nat.cast_le.mpr (certificateComplexityAt_le hc)).trans (Binary.inversion_drop le_top h.1 ht')

theorem realization (hx : R x = true) (ht : R ⊤ = false) (hb : R ⊥ = false) :
    ∃ T, Refines R T x ∧ size T = certificateComplexityAt R x ∧
      maximumPrice {T} = (certificateComplexityAt R x:ℝ) := by
  obtain ⟨S,hS,he⟩ := exists_isCertificate_card_eq R x
  obtain ⟨T,hx',hT,hc⟩ := minterm S hS hx ht hb
  have hh : Refines R T x := ⟨hx',hT⟩
  have h₁ := hh.price ht
  have h₂ : maximumPrice {T} ≤ (size T:ℝ) := maximum_complexity T
  have h₃ := hc.trans_eq he
  exact ⟨T,hh,h₃.antisymm (Nat.cast_le.mp (h₁.trans h₂)),
    (h₂.trans (Nat.cast_le.mpr h₃)).antisymm h₁⟩

theorem Refines.excludes (e : BitString n ≃ Fin N)
    (h : Refines R T x) (hR : Excludes e s R) : Excludes e s T := by
  intro g hg
  exact Bool.eq_false_iff.mpr fun hT => by simpa [hR g hg] using h.2 _ hT

theorem Excludes.extremes (e : BitString n ≃ Fin N) (h : Excludes e s R) (hs : 0 < s) :
    R ⊤ = false ∧ R ⊥ = false :=
  ⟨h (fun _ => true) ((Synthesis.const (s := inputs n) true).complexity_le.trans hs),
    h (fun _ => false) ((Synthesis.const (s := inputs n) false).complexity_le.trans hs)⟩

theorem budget_gate (e : BitString n ≃ Fin N) (hs : 0 < s) :
    q ∈ Entropy.classicalBudgets e s ↔
      ∃ (T : BooleanFunction N) (x : BitString N), T x = true ∧ Excludes e s T ∧ size T ≤ q := by
  constructor
  · rintro ⟨R,x,hx,hR,hc⟩
    obtain ⟨ht,hb⟩ := hR.extremes e hs
    obtain ⟨T,hT,he,_⟩ := realization hx ht hb
    exact ⟨T,x,hT.1,hT.excludes e hR,he.trans_le hc⟩
  rintro ⟨T,x,hx,hT,hc⟩
  have hh : maximumPrice {T} ≤ (size T:ℝ) := maximum_complexity T
  exact ⟨T,x,hx,hT,(Nat.cast_le.mp ((exclusion_price e hs hT hx).trans hh)).trans hc⟩

theorem budget_price (e : BitString n ≃ Fin N) (hs : 0 < s) :
    q ∈ Entropy.classicalBudgets e s ↔
      ∃ (T : BooleanFunction N) (x : BitString N), T x = true ∧ Excludes e s T ∧
        maximumPrice {T} ≤ (q:ℝ) := by
  constructor
  · intro h
    obtain ⟨T,x,hx,hT,hc⟩ := (budget_gate e hs).mp h
    exact ⟨T,x,hx,hT,(maximum_complexity T).trans (Nat.cast_le.mpr hc)⟩
  rintro ⟨T,x,hx,hT,hc⟩
  exact ⟨T,x,hx,hT,Nat.cast_le.mp ((exclusion_price e hs hT hx).trans hc)⟩

end Coherent.Table

end QGCT.Masking
