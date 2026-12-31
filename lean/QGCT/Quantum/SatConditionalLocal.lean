module

public import QGCT.Quantum.SatConditionalJoin

/-!
# Pricing a reused signal after all earlier observations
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

/-- Every selected wire is priced separately on each fiber of the
public data and the earlier selected values. -/
def prior (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (w : Pins C) (x : BitString n) :=
  univ.filter fun y => θ x = θ y ∧ ∀ u ∈ R, u.rank < w.rank →
    observe C e u x = observe C e u y

def options (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Pins C) (A : Finset (BitString n)) : Set ℕ :=
  {m | ∃ F : Formula signature n, F.leafSize ≤ m ∧
    ∀ x ∈ A, F.eval interpretation x = observe C e w x}

def least (C : Circuit signature L 1) (e : BitString n → BitString L)
    (w : Pins C) (A : Finset (BitString n)) := sInf (options C e w A)

lemma fits (hp : Projection e) (w : Pins C) (A : Finset (BitString n)) :
    least C e w A ∈ options C e w A := by
  refine Nat.sInf_mem ⟨cost C e ∅ w,?_⟩
  exact segment hp (fun _ h => (notMem_empty _ h).elim)

lemma least_mono (hp : Projection e) (w : Pins C) (hs : A ⊆ B) :
    least C e w A ≤ least C e w B := by
  obtain ⟨F,hF,hx⟩ := fits (C:=C) hp w B
  exact Nat.sInf_le (s:=options C e w A) ⟨F,hF,fun x h => hx x (hs h)⟩

lemma least_zero (h : ∃ c, ∀ x ∈ A, observe C e w x = c) : least C e w A = 0 := by
  obtain ⟨c,hc⟩ := h
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s:=options C e w A)
    ⟨.const c,by simp,fun x hx => (hc x hx).symm⟩)

lemma least_prior (hp : Projection e) (R : Finset (Pins C)) (θ : BitString n → I)
    (w : Pins C) (x : BitString n) :
    least C e w (prior C e R θ w x) ≤ cost C e R w :=
  Nat.sInf_le (s:=options C e w (prior C e R θ w x)) (segment hp (fun u hu hr =>
    ⟨observe C e u x,fun _ h => ((mem_filter.mp h).2.2 u hu hr).symm⟩))

/-- This charge is zero when a signal is determined by previous
observations. Otherwise it is the best cost on that particular fiber. -/
def charge (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (w : Pins C) (x : BitString n) :=
  least C e w (prior C e R θ w x)

def bill (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R P : Finset (Pins C)) (θ : BitString n → I) (p : BitString n → ℝ)
    (A : Finset (BitString n)) :=
  ∑ w ∈ P, ∑ x ∈ A, p x ^ 2 * charge C e R θ w x

lemma bill_nonneg : 0 ≤ bill C e R P θ p A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma bill_le (hp : Projection e) (R P : Finset (Pins C)) (θ : BitString n → I)
    (p : BitString n → ℝ) (A : Finset (BitString n)) :
    bill C e R P θ p A ≤ (∑ w ∈ P, cost C e R w : ℕ) * energy p A := by
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [mul_comm,energy,sum_mul]
  exact sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least_prior hp R θ w x)) (sq_nonneg _)

lemma bill_join (hd : Disjoint B U) :
    bill C e R P θ p (B ∪ U) = bill C e R P θ p B + bill C e R P θ p U := by
  simp only [bill,sum_union hd,sum_add_distrib]


lemma bill_step (hp : Projection e) (hw : w ∈ P)
    (hi : ∀ x ∈ A, ∀ y ∈ A, θ x = θ y)
    (hs : ∀ u ∈ R, u.rank < w.rank → ∃ c, ∀ x ∈ A, observe C e u x = c) :
    bill C e R (P.erase w) θ p A + least C e w A * energy p A ≤ bill C e R P θ p A := by
  have he (x) (hx : x ∈ A) : A ⊆ prior C e R θ w x := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,hi _ hx _ hy,fun u hu hr => ?_⟩
    obtain ⟨c,hc⟩ := hs u hu hr
    exact (hc x hx).trans (hc y hy).symm
  unfold bill
  conv_rhs => rw [← sum_erase_add _ _ hw]
  gcongr
  rw [mul_comm,energy,sum_mul]
  exact sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (least_mono hp w (he x hx))) (sq_nonneg _)

end QGCT.Quantum.SatConditional
