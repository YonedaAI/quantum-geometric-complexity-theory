module

public import QGCT.Quantum.SatCorrelationAdvantage

/-!
# Exact correlation as imbalance in a public fiber
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z}
/-- The record augmented with the explicitly observed positions. -/
def sample (θ : BitString n → I) (S : Finset (Fin n)) (x : BitString n) :=
  (θ x, fun i : ↥S => x i)

def cell (θ : BitString n → I) (S : Finset (Fin n))
    (c : I × (↥S → Bool)) := univ.filter fun x => sample θ S x = c

@[simp] lemma sample_eq {S : Finset (Fin n)} {x y : BitString n} :
    sample θ S x = sample θ S y ↔ θ x = θ y ∧ ∀ i ∈ S, x i = y i := by
  simp [sample,funext_iff]

lemma cancels_iff : Cancels θ k w ↔ ∀ (S : Finset (Fin n)), S.card ≤ k →
    ∀ c, ∑ x ∈ cell θ S c, w x = 0 := by
  constructor
  · intro hw S hS c
    let p := fun x => if sample θ S x = c then (1:ℂ) else 0
    have hp : Local θ k p := by
      refine ⟨S,hS,fun x y h a => ?_⟩
      simp only [p,sample_eq.mpr ⟨h,a⟩]
    simpa [p,cell,sum_filter] using hw p hp
  intro hw g hg
  obtain ⟨S,hS,hg⟩ := hg
  have ht : ∀ x ∈ (univ : Finset (BitString n)), sample θ S x ∈ univ.image (sample θ S) :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  refine Eq.trans ?_ (show (∑ y ∈ cell θ S (sample θ S x), w y) * g x = 0 by
    rw [hw S hS,mul_eq_zero];simp)
  rw [sum_mul]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h,a⟩ := sample_eq.mp (mem_filter.mp hy).2
  rw [hg y x h a]

/-- Above-chance weighted accuracy certifies actual imbalance in a
single public fiber after observing at most the charged number of bits. -/
theorem Covers.imbalance {b : Budget} {h : BooleanFunction n} {μ : BitString n → ℝ}
    (hb : Covers D θ b T) (ha : ∑ x, μ x * advantage D T h x ≠ 0) :
    ∃ S : Finset (Fin n), S.card ≤ b.total T ∧
      ∃ c, ∑ x ∈ cell θ S c, signed h μ x ≠ 0 := by
  by_contra! hz
  exact ha (hb.zero (cancels_iff.mpr hz))

end QGCT.Quantum.SatCorrelation
