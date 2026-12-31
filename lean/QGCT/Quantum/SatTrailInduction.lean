module

public import QGCT.Quantum.SatTrailSplit

/-!
# A single induction for count and information lower bounds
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

/-- A charge may depend on the surviving cell and every request
still scheduled. Its decrease must pay for the next binary split. -/
structure Reserve (C : Circuit signature L 1) (e : BitString n → BitString L)
    (t : ℕ) (p : BitString n → ℝ)
    (valid : Finset (BitString n) → (BitString n → Finset (Pins C)) → Prop)
    (J₀ : Finset (BitString n) → (BitString n → Finset (Pins C)) → ℝ) : Prop where
  floor : ∀ {A F}, valid A F → energy p A ≤ J₀ A F
  next : ∀ {A F w}, valid A F → First C e t A F w →
    (∀ a, valid (side C e A w a) (rest F w)) ∧
    let B := side C e A w true
    let U := side C e A w false
    let Δ := J₀ A F - (J₀ B (rest F w) + J₀ U (rest F w))
    0 ≤ Δ ∧ 4 * energy p B * energy p U ≤ energy p A * Δ

lemma Reserve.branch (hs : Reserve C e t p valid J₀)
    (hw : Witness W p) (hp : Projection e) (hf : First C e t A F w)
    (hv : valid A F)
    (h : ∀ a, let B := side C e A w a
              rectangle W B B ^ 2 ≤ expense C e p B (rest F w) * J₀ B (rest F w)) :
    rectangle W A A ^ 2 ≤ expense C e p A F * J₀ A F := by
  let B := side C e A w true
  let U := side C e A w false
  let T := rest F w
  let J' := J₀ B T + J₀ U T
  obtain ⟨hn,hΔ,hg⟩ := hs.next hv hf
  have hc : Certified W p B U (least C e w A) := split_gate hw hp w
  have ht : (2 * rectangle W B U) ^ 2 ≤
      least C e w A * energy p A * (J₀ A F - J') := by
    unfold Certified at hc
    unfold J' T
    change 4 * energy p B * energy p U ≤
      energy p A * (J₀ A F - (J₀ B (rest F w) + J₀ U (rest F w))) at hg
    linarith only [hc,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) (least C e w A))]
  have hj (a) := (energy_nonneg _ _).trans (hs.floor (hn a))
  have hb := sq_add expense_nonneg expense_nonneg (hj true) (hj false) (h true) (h false)
  have hx := sq_add (add_nonneg expense_nonneg expense_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _))
    (add_nonneg (hj true) (hj false)) hΔ hb ht
  rw [mass_step hw C e A w,hf.expense_step p]
  rwa [add_sub_cancel] at hx

theorem Schedule.charge (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hw : Witness W p) (ho : Separates C e W)
    (hs : Reserve C e t p valid J₀) (hv : valid A F) :
    rectangle W A A ^ 2 ≤ expense C e p A F * J₀ A F := by
  suffices ∀ m, ∀ (B : Finset (BitString n)) (T : BitString n → Finset (Pins C)),
      (B.biUnion T).card ≤ m → Schedule C e R t B T → valid B T →
      rectangle W B B ^ 2 ≤ expense C e p B T * J₀ B T from this _ A F le_rfl hf hv
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B T hm hb hz
    rcases (B.biUnion T).eq_empty_or_nonempty with h|h
    · have he (x) (hx : x ∈ B) : T x = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
        have hm : w ∈ B.biUnion T := mem_biUnion.mpr ⟨x,hx,hw⟩
        simp [h] at hm
      rw [expense_done _ he]
      exact (base hw hp ho B).trans (mul_le_mul_of_nonneg_left (hs.floor hz)
        (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _)))
    obtain ⟨w,hh⟩ := hb.first hp ht h
    obtain ⟨_,hn⟩ := h
    obtain ⟨x,hx,_⟩ := mem_biUnion.mp hn
    exact hs.branch hw hp hh hz fun a =>
      ih _ ((hh.reduces ⟨x,hx⟩ a).trans_le hm) _ _ le_rfl (hh.step hp hb a) ((hs.next hz hh).1 a)


end QGCT.Quantum.SatTrail
