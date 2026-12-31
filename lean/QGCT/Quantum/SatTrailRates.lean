module

public import QGCT.Quantum.SatTrailSharing

/-!
# Expense bounds for arbitrary sharing and for dense candidate sets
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

lemma cap_bound (C : Circuit signature L 1) (e : BitString n → BitString L)
    (A : Finset (BitString n)) (ht : 1 ≤ t) : cap C e A t ≤ (2*C.size+1)*t := by
  refine le_trans ?_ (Nat.mul_le_mul_right t (slots C e))
  rw [add_mul,sum_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ ht)
    (sum_le_sum fun _ _ => Nat.mul_le_mul (Nat.sub_le _ _) (min_le_left _ _))

lemma Schedule.small (hf : Schedule C e R t A F) (hx : x ∈ A) (hw : w ∈ R) :
    residualSize C e A (F x) x w ≤ t := by
  unfold residualSize
  split
  · exact Nat.zero_le _
  rename_i hn
  exact not_lt.mp fun h => hn ((hf _ hx _).mpr ⟨hw,h⟩)

lemma Schedule.local_le (hf : Schedule C e univ t A F) (hp : Projection e)
    (ht : 1 ≤ t) (hx : x ∈ A) (w : Pins C) :
    localSize C e A (F x) x w ≤ 2*t := by
  cases w with
  | input i =>
    exact (least_input hp i _).trans ((input_small _ _).trans (by omega))
  | gate g =>
    refine (gate_le hp _ _ _ _).trans ?_
    refine (sum_le_sum fun _ _ => hf.small hx (mem_univ _)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Unbranched.arity_le_two _)

lemma Schedule.spent_le (hf : Schedule C e univ t A F) (hp : Projection e)
    (ht : 1 ≤ t) (hx : x ∈ A) :
    spent C e A (F x) x ≤ (F x).card * (2*t) + t := by
  have hh := sum_le_sum (s:=F x) (fun w _ => hf.local_le hp ht hx w)
  rw [sum_const,smul_eq_mul] at hh
  exact Nat.add_le_add hh ((output_le hp).trans (hf.small hx (mem_univ _)))

lemma Schedule.spent_ge (hf : Schedule C e R t A F) (hx : x ∈ A) :
    (F x).card * (t+1) ≤ spent C e A (F x) x := by
  have hh := sum_le_sum (s:=F x) (fun w hw => Nat.succ_le_iff.mpr ((hf x hx w).mp hw).2)
  rw [sum_const,smul_eq_mul] at hh
  exact hh.trans (Nat.le_add_right _ _)

lemma Schedule.saved_ge (hf : Schedule C e (signals C) t A F) (hx : x ∈ A) :
    (F x).card ≤ saved C (F x) := by
  have hh (w) (hw : w ∈ F x) : 1 ≤ uses C w - 1 := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ((hf x hx w).mp hw).1
    have hu := (mem_shared _).mp hg
    omega
  unfold saved
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum hh

theorem Schedule.expense_all (hf : Schedule C e univ t A F) (hp : Projection e) (ht : 1 ≤ t)
    (p : BitString n → ℝ) :
    expense C e p A F ≤ lengthSum C p A F * (2*t) + energy p A * t := by
  rw [expense,lengthSum,energy,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf.spent_le hp ht hx) (sq_nonneg _)

theorem Schedule.expense_shared (hf : Schedule C e (signals C) t A F)
    (hp : Projection e) (ht : 1 ≤ t) (p : BitString n → ℝ) :
    expense C e p A F + lengthSum C p A F * t ≤ energy p A * cap C e A t := by
  rw [expense,lengthSum,energy,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hh := (Nat.add_le_add_left (Nat.mul_le_mul_right t (hf.saved_ge hx))
    (spent C e A (F x) x)).trans (hf.capped hp ht Subset.rfl hx)
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (sq_nonneg _)


end QGCT.Quantum.SatTrail
