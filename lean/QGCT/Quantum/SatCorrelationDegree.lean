module

public import QGCT.Quantum.SatNeighborWires

/-!
# Relative degree from cancellation of elementary observations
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
/-- Elementary observations read only θ and some fixed k input positions.
There is no restriction on the function of these observations. -/
def Local (θ : BitString n → I) (k : ℕ) (f : BitString n → ℂ) :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ x y, θ x = θ y →
    (∀ i ∈ S, x i = y i) → f x = f y

def Cancels (θ : BitString n → I) (k : ℕ) (w : BitString n → ℂ) : Prop :=
  ∀ f, Local θ k f → ∑ x, w x * f x = 0

/-- Relative degree in dual form. Every complex weighting that annihilates
all k-coordinate tests on the fibers of θ must annihilate the signal.
This definition needs no choice of a polynomial representative. -/
def Degree (θ : BitString n → I) (k : ℕ) (f : BitString n → ℂ) : Prop :=
  ∀ w, Cancels θ k w → ∑ x, w x * f x = 0

lemma Local.degree (h : Local θ k f) : Degree θ k f := fun _ hw => hw _ h

lemma Local.mono (h : Local θ k f) (hk : k ≤ m) : Local θ m f := by
  obtain ⟨S,hS,h⟩ := h
  exact ⟨S,hS.trans hk,h⟩

lemma Local.product (hf : Local θ k f) (hg : Local θ m g) :
    Local θ (k+m) (fun x => f x * g x) := by
  obtain ⟨S,hS,hf⟩ := hf
  obtain ⟨T,hT,hg⟩ := hg
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add hS hT),?_⟩
  intro x y he hu
  dsimp only
  rw [hf x y he (fun i h => hu i (mem_union_left _ h)),
    hg x y he (fun i h => hu i (mem_union_right _ h))]

lemma Local.conjugate (hf : Local θ k f) : Local θ k (fun x => conj (f x)) := by
  obtain ⟨S,hS,hf⟩ := hf
  exact ⟨S,hS,fun x y h s => congrArg _ (hf x y h s)⟩

namespace Degree

lemma public_value (h : ∀ x y, θ x = θ y → f x = f y) : Degree θ k f :=
  Local.degree ⟨∅,by simp,fun x y e _ => h x y e⟩

lemma constant (c : ℂ) : Degree θ k (fun _ => c) := public_value (fun _ _ _ => rfl)

lemma mono (h : Degree θ k f) (hk : k ≤ m) : Degree θ m f :=
  fun w hw => h w (fun _ hf => hw _ (hf.mono hk))

lemma plus (hf : Degree θ k f) (hg : Degree θ k g) :
    Degree θ k (fun x => f x + g x) := by
  intro w hw
  simp only [mul_add,sum_add_distrib,hf w hw,hg w hw,add_zero]

lemma minus (hf : Degree θ k f) (hg : Degree θ k g) :
    Degree θ k (fun x => f x - g x) := by
  intro w hw
  simp only [mul_sub,sum_sub_distrib,hf w hw,hg w hw,sub_zero]

lemma sum {J : Type*} {F : J → BitString n → ℂ} (s : Finset J)
    (h : ∀ i ∈ s, Degree θ k (F i)) :
    Degree θ k (fun x => ∑ i ∈ s, F i x) := by
  intro w hw
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => h i hi w hw

lemma conjugate (hf : Degree θ k f) : Degree θ k (fun x => conj (f x)) := by
  intro w hw
  have hg : Cancels θ k (fun x => conj (w x)) := by
    intro g hg
    have h := congrArg (conj : ℂ → ℂ) (hw _ hg.conjugate)
    simpa using h
  have h := congrArg (conj : ℂ → ℂ) (hf _ hg)
  simpa using h

lemma product (hf : Degree θ k f) (hg : Degree θ m g) :
    Degree θ (k+m) (fun x => f x * g x) := by
  intro w hw
  have hu : Cancels θ m (fun x => w x * f x) := by
    intro B hB
    have ha : Cancels θ k (fun x => w x * B x) := by
      intro A hA
      simpa only [mul_assoc,mul_comm (B _) (A _)] using hw _ (hA.product hB)
    simpa only [mul_assoc,mul_comm (B _) (f _)] using hf _ ha
  simpa only [mul_assoc] using hg _ hu

end Degree

end QGCT.Quantum.SatCorrelation
