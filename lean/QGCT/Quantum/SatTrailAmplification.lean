module

public import QGCT.Quantum.SatTrailInformation

/-!
# Only the unresolved part of an expensive request pays the split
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

def amplitude (C : Circuit signature L 1) (e : BitString n → BitString L)
    (p : BitString n → ℝ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C)) :=
  Real.sqrt (termWidth C e (C.outputs 0)) * energy p A +
    tally C e p A F (fun w => Real.sqrt (width C e w))

lemma First.amplitude_step (hw : First C e t A F w) (p : BitString n → ℝ) :
    amplitude C e p A F = amplitude C e p (side C e A w true) (rest F w) +
      amplitude C e p (side C e A w false) (rest F w) +
        Real.sqrt (width C e w) * variation C e p A w := by
  obtain ⟨he,hd⟩ := sides C e A w
  have ht : energy p A = energy p (side C e A w true) + energy p (side C e A w false) :=
    (congrArg (energy p) he).symm.trans (energy_join p hd)
  unfold amplitude
  rw [hw.tally_step,ht]
  ring

lemma First.amplify (hh : First C e t A F w) (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hn : A.Nonempty) (hw : Witness W p) :
    2 * rectangle W (side C e A w true) (side C e A w false) ≤
      Real.sqrt (width C e w) * variation C e p A w * Real.sqrt t := by
  have hc : Certified W p (side C e A w true) (side C e A w false) (least C e w A) :=
    split_gate hw hp w
  have hx : (least C e w A:ℝ) ≤ width C e w * (t:ℝ) := by
    exact_mod_cast hh.width_bound hf hp ht hn
  have hb := mul_le_mul_of_nonneg_right hx (mul_nonneg
    (energy_nonneg p (side C e A w true)) (energy_nonneg p (side C e A w false)))
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) variation_nonneg)
    (Real.sqrt_nonneg _))
  rw [mul_pow _ (Real.sqrt t),mul_pow (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _),variation_sq]
  unfold Certified at hc
  linarith only [hc,hb]

lemma root_bound {x E : ℝ} {a b t : ℕ} (h : x ≤ Real.sqrt a * E) (he : 0 ≤ E)
    (ha : a ≤ b*t) : x ≤ (Real.sqrt b * E) * Real.sqrt t := by
  refine h.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr ha)) he).trans_eq ?_)
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem Schedule.amplify (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (hw : Witness W p) (ho : Separates C e W) :
    rectangle W A A ≤ amplitude C e p A F * Real.sqrt t := by
  refine hf.cells (Q:=fun B T => rectangle W B B ≤ amplitude C e p B T * Real.sqrt t)
    hp ht ?_ ?_
  · intro B T hb he
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h,rectangle,amplitude,energy,tally]
    have hh := hb.width_output hp ht hx
    simp only [he x hx,outputSize,finalCell,notMem_empty,false_implies,implies_true,filter_true] at hh
    rw [amplitude,tally_done _ _ he,add_zero]
    exact root_bound (signed_root (base hw hp ho B) (energy_nonneg _ _)) (energy_nonneg _ _) hh
  intro B T w hb hn hh ih
  rw [mass_step hw C e B w,hh.amplitude_step p,add_mul,add_mul]
  exact add_le_add (add_le_add (ih true) (ih false)) (hh.amplify hb hp ht hn hw)


end QGCT.Quantum.SatTrail
