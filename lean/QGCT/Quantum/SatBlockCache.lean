module

public import QGCT.Quantum.SatBlockBalanced

/-!
# Balanced shared blocks with a quadratic total formula budget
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

/-- Add a reusable block parity to any compatible program.
The bounds are increments to gate count and total exposed cost. -/
def Cached (e : BitString n → BitString L) (η : ℕ → ℕ) (b g p : ℕ) :=
  ∀ ⦃a c : ℕ⦄ ⦃S : Set (BooleanFunction n)⦄ ⦃A : Finset (Fin n)⦄,
    raw n ⊆ S → Ready e η S [] a c → Fits A b →
      ∃ T : Set (BooleanFunction n),
        S ⊆ T ∧ parityOn A ∈ T ∧ Ready e η T [] (a+g) (c+p)

lemma Cached.weaken {g' p' : ℕ} (h : Cached e η b g p) (hg : g ≤ g') (hp : p ≤ p') :
    Cached e η b g' p' := by
  intro a c S A hS hR hA
  obtain ⟨T,hT,hf,ht⟩ := h hS hR hA
  exact ⟨T,hT,hf,ht.weaken (by omega) (by omega)⟩

lemma singleton (e : BitString n → BitString L) (η : ℕ → ℕ) :
    Cached e η 1 0 0 := by
  intro a c S A hS hR hA
  obtain ⟨i,rfl⟩ := hA.single
  exact ⟨S,Set.Subset.rfl,hS ⟨i,funext fun x => by simp⟩,hR⟩

lemma Cached.double (h : Cached e η b g p)
    (hc : ∀ A : Finset (Fin n), Fits A (2*b) → η (minimum (parityOn A)) ≤ s) :
    Cached e η (2*b) (2*g+4) (2*p+s) := by
  intro a c S A hS hR hA
  by_cases hU : Fits A b
  · obtain ⟨T,hT,hf,ht⟩ := h hS hR hU
    exact ⟨T,hT,hf,ht.weaken (by omega) (by omega)⟩
  obtain ⟨U,V,hd,rfl,hu,hv⟩ := hA.halves hU
  obtain ⟨X,hX,hU,h₁⟩ := h hS hR hu
  obtain ⟨Y,hY,hV,h₂⟩ := h (hS.trans hX) h₁ hv
  have hv := Recipe.split hd (.read (hY hU)) (.read hV)
  have ht := (hv.emit h₂).publish (hc _ hA)
  exact ⟨_,(hX.trans hY).trans (Set.subset_insert _ _),Set.mem_insert _ _,
    ht.weaken (by omega) (by omega)⟩

theorem balanced (e : BitString n → BitString L) (hη : ∀ i, η i ≤ i) (k : ℕ) :
    Cached e η (2^k) (4*(2^k-1)) (2*(2^k)^2) := by
  induction k with
  | zero => exact (singleton e η).weaken (by norm_num) (by norm_num)
  | succ k ih =>
    have hh : ∀ A : Finset (Fin n), Fits A (2*2^k) →
        η (minimum (parityOn A)) ≤ (2^(k+1))^2 :=
      fun _ h => (hη _).trans (minimum_le (k:=k+1) (by rwa [pow_succ']))
    rw [pow_succ' 2 k]
    refine (ih.double hh).weaken ?_ ?_
    · have hu : 1 ≤ 2^k := one_le_pow₀ (by norm_num)
      omega
    rw [pow_succ' 2 k]
    exact le_of_eq (by ring)


end QGCT.Quantum.SatBlock
