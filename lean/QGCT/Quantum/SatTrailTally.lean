module

public import QGCT.Quantum.SatTrailUncertainty

/-!
# Conditional standard deviations along the true chronological path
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

variable {a : Bool}

lemma First.tally_side (hw : First C e t A F w) (f : Pins C → ℝ)
    (p : BitString n → ℝ) (hx : x ∈ side C e A w a) :
    (∑ v ∈ F x, f v * scoreAt C e p A (F x) x v) =
      (∑ v ∈ rest F w x, f v * scoreAt C e p (side C e A w a) (rest F w x) x v) +
        f w * uncertainty C e p A w := by
  have ha := (side_eq hx).1
  rw [← sum_erase_add _ _ (hw.chosen x ha)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun u hu => ?_) ?_
  · rw [scoreAt,scoreAt,rest,history_step hx (hw.chosen x ha) (hw.strict ha hu)]
  rw [scoreAt,first_history (hw.minimal x ha)]

lemma First.tally_step (hw : First C e t A F w) (f : Pins C → ℝ)
    (p : BitString n → ℝ) :
    tally C e p A F f = tally C e p (side C e A w true) (rest F w) f +
      tally C e p (side C e A w false) (rest F w) f + f w * variation C e p A w := by
  obtain ⟨he,hd⟩ := sides C e A w
  have h (a) : (∑ x ∈ side C e A w a, p x ^ 2 *
        ∑ v ∈ F x, f v * scoreAt C e p A (F x) x v) =
      tally C e p (side C e A w a) (rest F w) f +
        energy p (side C e A w a) * (f w * uncertainty C e p A w) := by
    rw [tally,energy,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun x hx => by rw [hw.tally_side f p hx,mul_add]
  have ht : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  rw [tally]
  conv_lhs => arg 1; rw [← he]
  rw [sum_union hd,h,h,← variation_eq,ht]
  ring

lemma Schedule.cells (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    {Q : Finset (BitString n) → (BitString n → Finset (Pins C)) → Prop}
    (done : ∀ B T, Schedule C e R t B T → (∀ x ∈ B, T x = ∅) → Q B T)
    (step : ∀ B T w, Schedule C e R t B T → B.Nonempty → First C e t B T w →
      (∀ a, Q (side C e B w a) (rest T w)) → Q B T) : Q A F := by
  suffices ∀ m, ∀ (B : Finset (BitString n)) (T : BitString n → Finset (Pins C)),
      (B.biUnion T).card ≤ m → Schedule C e R t B T → Q B T from this _ A F le_rfl hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B T hm hb
    rcases (B.biUnion T).eq_empty_or_nonempty with h|h
    · exact done B T hb fun x hx => eq_empty_iff_forall_notMem.mpr fun w hw => by
        have hh : w ∈ B.biUnion T := mem_biUnion.mpr ⟨x,hx,hw⟩
        simp [h] at hh
    obtain ⟨w,hh⟩ := hb.first hp ht h
    obtain ⟨_,hn⟩ := h
    obtain ⟨x,hx,_⟩ := mem_biUnion.mp hn
    exact step B T w hb ⟨x,hx⟩ hh fun a =>
      ih _ ((hh.reduces ⟨x,hx⟩ a).trans_le hm) _ _ le_rfl (hh.step hp hb a)


end QGCT.Quantum.SatTrail
