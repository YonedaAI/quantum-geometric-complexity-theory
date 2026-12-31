module

public import QGCT.Quantum.SatBlockCache

/-!
# Private balanced formulas applied to banks of shared blocks
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {a c : ℕ}

/-- Precompute the parity of each block once. Keep the outer
combination as a private formula until it is actually used. -/
theorem Cached.forest (hc : Cached e η b g p) (hS : raw n ⊆ S)
    (hR : Ready e η S [] a c) (hA : Fits A (2^k*b)) :
    ∃ (T : Set (BooleanFunction n)) (i : ℕ), S ⊆ T ∧
      Ready e η T [] (a+2^k*g) (c+2^k*p) ∧
      Recipe T (parityOn A) i ∧ i+2 ≤ 2*(2^k)^2 := by
  induction k generalizing S a c A with
  | zero =>
    rw [pow_zero,one_mul] at hA
    obtain ⟨T,hT,hf,ht⟩ := hc hS hR hA
    exact ⟨T,0,hT,by simpa using ht,.read hf,by norm_num⟩
  | succ k ih =>
    rw [pow_succ' 2 k,mul_assoc] at hA
    by_cases ha : Fits A (2^k*b)
    · obtain ⟨T,i,hT,ht,hf,hi⟩ := ih hS hR ha
      rw [pow_succ' 2 k]
      refine ⟨T,i,hT,ht.weaken ?_ ?_,hf,?_⟩
      · linarith only [Nat.zero_le (2^k*g)]
      · linarith only [Nat.zero_le (2^k*p)]
      nlinarith
    obtain ⟨U,V,hd,rfl,hu,hv⟩ := hA.halves ha
    obtain ⟨X,i,hX,h₁,hU,hi⟩ := ih hS hR hu
    obtain ⟨Y,j,hY,h₂,hV,hj⟩ := ih (hS.trans hX) h₁ hv
    refine ⟨Y,_,hX.trans hY,h₂.weaken ?_ ?_,Recipe.split hd (hU.mono hY) hV,?_⟩
    · rw [pow_succ' 2 k]
      exact le_of_eq (by ring)
    · rw [pow_succ' 2 k]
      exact le_of_eq (by ring)
    rw [pow_succ' 2 k]
    linarith only [hi,hj]

theorem Cached.emit (hc : Cached e η b g p) (hS : raw n ⊆ S)
    (hR : Ready e η S [] a c) (hA : Fits A (2^k*b)) :
    ∃ T : Set (BooleanFunction n), S ⊆ T ∧
      Ready e η T [parityOn A] (a+2^k*g+2*(2^k)^2) (c+2^k*p) := by
  obtain ⟨T,i,hT,ht,hf,hi⟩ := hc.forest hS hR hA
  exact ⟨T,hT,(hf.emit ht).weaken (by omega) le_rfl⟩

theorem Cached.group (hc : Cached e η b g p) (hη : ∀ i, η i ≤ s) (k : ℕ) :
    Cached e η (2^k*b) (2^k*g+2*(2^k)^2) (2^k*p+s) := by
  intro a c S A hS hR hA
  obtain ⟨T,hT,ht⟩ := hc.emit hS hR hA
  exact ⟨_,hT.trans (Set.subset_insert _ _),Set.mem_insert _ _,
    (ht.publish (hη _)).weaken (by omega) (by omega)⟩


end QGCT.Quantum.SatBlock
