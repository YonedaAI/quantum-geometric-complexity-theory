module

public import QGCT.Quantum.SatReuseFlip

/-!
# Exact unpredictability despite cheap unrestricted reuse
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

open QGCT.Quantum.SatConditional

variable {L : ℕ} {D : Circuit signature L 1} {e : BitString (k+1) → BitString L}

section

lemma flipped_residual (r g p : BitString n → ℝ) {σ : Equiv.Perm (BitString n)}
    (hr : ∀ x, r (σ x) = -r x) (hs : ∀ x, r x ^ 2 = 1)
    (hg : ∀ x, g (σ x) = g x) (hp : ∀ x, p (σ x) = p x) :
    (∑ x, p x ^ 2 * (r x - g x)^2) =
      energy p univ + ∑ x, p x ^ 2 * g x ^ 2 := by
  have ht := Equiv.sum_comp σ (fun x => p x ^ 2 * (r x - g x)^2)
  simp only [hp,hg,hr] at ht
  have hd : (∑ x, p x ^ 2 * (-r x - g x)^2) + (∑ x, p x ^ 2 * (r x - g x)^2) =
      2 * (energy p univ + ∑ x, p x ^ 2 * g x ^ 2) := by
    rw [← sum_add_distrib,energy,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    nlinarith only [congrArg (p x ^ 2 * ·) (hs x)]
  linarith only [ht,hd]

end

namespace Family

variable (F : Family D e m)

def selected : Finset (Pins D) := univ.image (fun i => Wire.gate (F.gates i))

lemma selected_sub : F.selected ⊆ signals D := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact mem_image_of_mem _ (F.shared i)

/-- One may use the correct final answer, the tag and all the other
selected gates, including those strictly later in the DAG. -/
def Other (g : Pins D → BitString (k+1) → ℝ) :=
  ∀ i x y, F.labels y = F.labels x → response D e y = response D e x →
    (∀ j, j ≠ i → released D e F.gates y j = released D e F.gates x j) →
    g (.gate (F.gates i)) y = g (.gate (F.gates i)) x

def PublicWeight (p : BitString (k+1) → ℝ) :=
  ∀ x y, F.labels y = F.labels x → response D e y = response D e x → p y = p x

variable {F} {g : Pins D → BitString (k+1) → ℝ} {p : BitString (k+1) → ℝ}

theorem per_gate (hg : F.Other g) (hp : F.PublicWeight p) (i : Fin m) :
    SatConditional.residual D e (.gate (F.gates i)) g p univ =
      energy p univ + ∑ x, p x ^ 2 * g (.gate (F.gates i)) x ^ 2 := by
  obtain ⟨σ,hσ⟩ := F.intervention i
  refine flipped_residual (fun x => spin (released D e F.gates x i)) _ _ (σ:=σ)
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · rw [(hσ x).2.2.1]
    cases released D e F.gates x i <;> norm_num [spin]
  · cases released D e F.gates x i <;> norm_num [spin]
  · exact hg i x (σ x) (hσ x).1 (hσ x).2.1 (hσ x).2.2.2
  exact hp x (σ x) (hσ x).1 (hσ x).2.1

/-- Exact mean squared error on the selected shared gates. Any
weighting by the tag and answer is allowed, including zero-mass cells. -/
theorem exact_risk (hg : F.Other g) (hp : F.PublicWeight p) (hn : 0 < energy p univ) :
    risk D e F.selected g p = m +
      (∑ i, ∑ x, p x ^ 2 * g (.gate (F.gates i)) x ^ 2) / energy p univ := by
  rw [risk,loss,selected,sum_image (by
    intro i _ j _ he
    exact F.gates.injective (Wire.gate.inj he))]
  simp only [per_gate hg hp,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [add_div,mul_div_cancel_right₀ _ hn.ne']

end Family


end QGCT.Quantum.SatReuse
