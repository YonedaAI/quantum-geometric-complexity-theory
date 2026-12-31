module

public import QGCT.Gap.TupleCrossingAxes

/-!
# Shared labels and cross labels each cost one final gate
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


theorem both_shared (hv : mode P v = none) (h : ∀ b, endpoint P s v b u = true) : u = v := by
  obtain ⟨hp,hr,hm⟩ := compare (σ:=fun _ => s) h
  have he (b) := (hm b).2
  unfold paint at he
  simp only [hv] at he
  obtain ⟨hu,hc⟩ := shared_unique (fun b => (hm b).1) he
  exact identify hp (hu.trans hv.symm) hr hc

theorem shared (s : Bool) (hv : mode P v = none) :
    (fun x => decide (x=v)) =
      fun x => endpoint P s v false x && endpoint P s v true x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro rfl
    exact ⟨accepts (Or.inl hv),accepts (Or.inl hv)⟩
  exact fun h => both_shared (s:=s) hv (fun b => by cases b; exact h.1; exact h.2)

theorem both_cross (hv : mode P v = some b)
    (h : ∀ a, endpoint P (b ^^ a) v a u = true) : u = v := by
  obtain ⟨hp,hr,hm⟩ := compare (σ:=fun a => b ^^ a) h
  have h₁ := hm b
  have h₂ := (hm (!b)).2
  rw [show (b ^^ b) = false by cases b <;> decide] at h₁
  rw [show (b ^^ (!b)) = true by cases b <;> decide] at h₂
  unfold paint at h₁ h₂
  rw [hv] at h₁ h₂
  obtain ⟨hu,hc⟩ := cross_unique b h₁.1 h₁.2 h₂
  exact identify hp (hu.trans hv.symm) hr hc

theorem cross (hv : mode P v = some b) :
    (fun x => decide (x=v)) =
      fun x => endpoint P (b ^^ false) v false x && endpoint P (b ^^ true) v true x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro rfl
    have ha (a) : active (mode P x) (b ^^ a) a := Or.inr (by rw [hv]; simp)
    exact ⟨accepts (ha _),accepts (ha _)⟩
  exact fun h => both_cross hv (fun a => by cases a; exact h.1; exact h.2)

end Crossing

end Cells

end QGCT.Gap.Tuple