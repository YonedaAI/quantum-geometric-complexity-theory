module

public import QGCT.Quantum.SatTrailTally

/-!
# Uncertainty is bounded by every valid conditional information charge
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {valid : Finset (BitString n) → (BitString n → Finset (Pins C)) → Prop}
    {J₀ : Finset (BitString n) → (BitString n → Finset (Pins C)) → ℝ}

lemma First.length_step (hw : First C e t A F w) (p : BitString n → ℝ) :
    lengthSum C p A F = lengthSum C p (side C e A w true) (rest F w) +
      lengthSum C p (side C e A w false) (rest F w) + energy p A := by
  rw [length_eq,length_eq,length_eq,hw.levy_step]
  simp only [mul_one,energy]

theorem Schedule.tally_sq (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hs : Reserve C e t p valid J₀) (hv : valid A F) :
    tally C e p A F (fun _ => 1) ^ 2 ≤ lengthSum C p A F * (J₀ A F - energy p A) := by
  refine hf.cells (Q:=fun A F => valid A F →
    tally C e p A F (fun _ => 1) ^ 2 ≤ lengthSum C p A F * (J₀ A F - energy p A))
      hp ht ?_ ?_ hv
  · intro B T _ he h
    rw [tally_done _ _ he]
    exact (show (0:ℝ)^2 ≤ 0 by norm_num).trans
      (mul_nonneg length_nonneg (sub_nonneg.mpr (hs.floor h)))
  intro B T w _ _ hw ih h
  obtain ⟨hn,hΔ,hg⟩ := hs.next h hw
  let U := side C e B w true
  let V := side C e B w false
  let S := rest T w
  let D := J₀ B T - (J₀ U S + J₀ V S)
  have h₀ := sq_add length_nonneg length_nonneg
    (sub_nonneg.mpr (hs.floor (hn true))) (sub_nonneg.mpr (hs.floor (hn false)))
    (ih true (hn true)) (ih false (hn false))
  have hx : variation C e p B w ^ 2 ≤ energy p B * D := (variation_sq _ _ _ _ _).le.trans hg
  have hh := sq_add (add_nonneg length_nonneg length_nonneg)
    (energy_nonneg p B) (add_nonneg (sub_nonneg.mpr (hs.floor (hn true)))
      (sub_nonneg.mpr (hs.floor (hn false)))) hΔ h₀ hx
  obtain ⟨he,hd⟩ := sides C e B w
  have ht : energy p B = energy p U + energy p V :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  rw [hw.tally_step,one_mul,hw.length_step]
  refine hh.trans_eq ?_
  congr 1
  change J₀ U S - energy p U + (J₀ V S - energy p V) + D = J₀ B T - energy p B
  unfold D
  linarith only [ht]

def uncertaintySum (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) :=
  tally C e (ones n) univ F (fun _ => 1) / energy (ones n) univ

lemma uncertaintySum_nonneg : 0 ≤ uncertaintySum C e F :=
  div_nonneg (tally_nonneg fun _ => zero_le_one) (unit_pos _).le

lemma uncertaintySum_le : uncertaintySum C e F ≤ depth C F := by
  rw [uncertaintySum,depth,length_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (unit_pos _).le
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (sq_nonneg _)
  rw [one_mul]
  exact uncertainty_le


end QGCT.Quantum.SatTrail
