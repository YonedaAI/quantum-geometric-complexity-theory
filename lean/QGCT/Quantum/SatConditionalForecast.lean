module

public import QGCT.Quantum.SatConditionalLocal

/-!
# Causal forecasts for every reused signal
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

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
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {f : Pins C → BitString n → ℝ}

/-- No restriction on computing the forecast. It may know the public
information and the precise values of all earlier selected signals. -/
def Causal (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (f : Pins C → BitString n → ℝ) :=
  ∀ w ∈ R, ∀ x y, y ∈ prior C e R θ w x → f w x = f w y

def spin (b : Bool) : ℝ := if b then 1 else -1

def residual (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Pins C) (f : Pins C → BitString n → ℝ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :=
  ∑ x ∈ A, p x ^ 2 * (spin (observe C e w x) - f w x)^2

def loss (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) (f : Pins C → BitString n → ℝ) (p : BitString n → ℝ)
    (A : Finset (BitString n)) := ∑ w ∈ P, residual C e w f p A

lemma residual_nonneg : 0 ≤ residual C e w f p A :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma loss_nonneg : 0 ≤ loss C e P f p A := sum_nonneg fun _ _ => residual_nonneg

lemma loss_join (hd : Disjoint B U) :
    loss C e P f p (B ∪ U) = loss C e P f p B + loss C e P f p U := by
  simp only [loss,residual,sum_union hd,sum_add_distrib]

lemma Causal.fixed (hc : Causal C e R θ f) (hw : w ∈ R)
    (hi : ∀ x ∈ A, ∀ y ∈ A, θ x = θ y)
    (hs : ∀ u ∈ R, u.rank < w.rank → ∃ c, ∀ x ∈ A, observe C e u x = c) :
    ∃ a, ∀ x ∈ A, f w x = a := by
  rcases A.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · exact ⟨0,by simp [h]⟩
  refine ⟨f w y,fun x hx => hc w hw x y (mem_filter.mpr
    ⟨mem_univ _,hi _ hx _ hy,fun u hu hr => ?_⟩)⟩
  obtain ⟨c,hc⟩ := hs u hu hr
  exact (hc x hx).trans (hc y hy).symm

lemma residual_fixed (p : BitString n → ℝ) {a : ℝ}
    (ha : ∀ x ∈ A, f w x = a) (b : Bool) :
    residual C e w f p (A.filter fun x => observe C e w x = b) =
      energy p (A.filter fun x => observe C e w x = b) * (spin b - a)^2 := by
  rw [energy,sum_mul]
  exact sum_congr rfl fun x h => by rw [ha x (mem_filter.mp h).1,(mem_filter.mp h).2]

lemma residual_step (p : BitString n → ℝ)
    (cf : ∃ a, ∀ x ∈ A, f w x = a) :
    4 * energy p (A.filter fun x => observe C e w x = true) *
      energy p (A.filter fun x => observe C e w x = false) ≤ energy p A * residual C e w f p A := by
  obtain ⟨a,ha⟩ := cf
  let B := A.filter fun x => observe C e w x = true
  let U := A.filter fun x => observe C e w x = false
  have he : B ∪ U = A := halves _ _
  have hd : Disjoint B U := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact Bool.false_ne_true ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have hj : residual C e w f p A = residual C e w f p B + residual C e w f p U :=
    he ▸ sum_union hd
  rw [hj,show energy p A = _ from he ▸ energy_join p hd,residual_fixed p ha true,
    residual_fixed p ha false,show spin true = 1 by rfl,show spin false = -1 by rfl]
  nlinarith only [sq_nonneg (energy p B * (1-a) + energy p U * (-1-a))]


lemma join_loss (hs : ∀ x y, W x y = W y x) (hd : Disjoint A B)
    (ht : ∀ x ∈ A, ∀ y ∈ B, ρ x ≠ ρ y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : changed W ρ A ^ 2 ≤ a * loss C e (P.erase w) f p A)
    (hy : changed W ρ B ^ 2 ≤ b * loss C e (P.erase w) f p B)
    (hc : Certified W p A B M) (hw : w ∈ P)
    (hm : 4 * energy p A * energy p B ≤ energy p (A ∪ B) * residual C e w f p (A ∪ B)) :
    changed W ρ (A ∪ B) ^ 2 ≤
      (a + b + M * energy p (A ∪ B)) * loss C e P f p (A ∪ B) := by
  have ht₀ := sq_add ha hb loss_nonneg loss_nonneg hx hy
  have ht₁ : (2 * rectangle W A B) ^ 2 ≤
      M * energy p (A ∪ B) * residual C e w f p (A ∪ B) := by
    unfold Certified at hc
    nlinarith only [hc,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) M)]
  rw [← loss_join hd] at ht₀
  have hl : loss C e P f p (A ∪ B) = loss C e (P.erase w) f p (A ∪ B) +
      residual C e w f p (A ∪ B) := (sum_erase_add _ _ hw).symm
  rw [changed_join hs hd ht,hl]
  exact sq_add (add_nonneg ha hb) (mul_nonneg (Nat.cast_nonneg _) (energy_nonneg _ _))
    loss_nonneg residual_nonneg ht₀ ht₁

end QGCT.Quantum.SatConditional
