module

public import QGCT.Gap.ArcBudget

/-!
# All Boolean gate types obey the test budget

If an output starts with the wrong value, either every change
requires one fixed parent to change, or both parents start with
the wrong value and the output changes on their union.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

variable {A : Screen n m} {P : Family A}

def Cases (F : Bool → Bool → Bool) := ∀ a b c, F b c ≠ a →
  (∀ d e, F d e ≠ F b c → d ≠ b) ∨
  (∀ d e, F d e ≠ F b c → e ≠ c) ∨
  (b ≠ a ∧ c ≠ a ∧ ∀ d e, F d e ≠ F b c ↔ d ≠ b ∨ e ≠ c)

theorem and_cases : Cases Bool.and := by unfold Cases; decide

theorem or_cases : Cases Bool.or := by unfold Cases; decide

namespace Family

theorem constant (P : Family A) (S : Pool n) (a : Bool) : P.Budget S (fun _ => a) := by
  have hh : A.active (fun _ => a) = ∅ := by ext; simp
  apply ordinary
  · intro h
    have ht := P.live _ h
    rw [hh] at ht
    exact not_nonempty_empty ht
  intro i _ _ hi _
  have he := hi.1
  rw [hh] at he
  exact (notMem_empty i he).elim

theorem neg (P : Family A) (hf : f ∈ S) : P.Budget S (fun z => !(f z)) := by
  apply P.subsumed hf
  intro i hi
  exact Screen.mem_active.mpr fun he => Screen.mem_active.mp hi (congrArg Bool.not he)

theorem binary (P : Family A) (hf : f ∈ S) (hg : g ∈ S)
    (F : Bool → Bool → Bool) (hF : Cases F) : P.Budget S (fun z => F (f z) (g z)) := by
  let h : BooleanFunction n := fun z => F (f z) (g z)
  change P.Budget S h
  by_cases he : A.Wrong h
  · rcases hF A.sign (f A.base) (g A.base) he with hl|hr|⟨h₁,h₂,ht⟩
    · exact P.subsumed hf fun i hi => Screen.mem_active.mpr
        (hl _ _ (Screen.mem_active.mp hi))
    · exact P.subsumed hg fun i hi => Screen.mem_active.mpr
        (hr _ _ (Screen.mem_active.mp hi))
    apply P.split hf hg _ h₁ h₂
    ext i
    simp only [Screen.mem_active,h,mem_union]
    exact ht _ _
  apply P.correct hf hg _ he
  intro i hi
  apply mem_union.mpr
  rw [Screen.mem_active,Screen.mem_active]
  by_contra! hh
  exact Screen.mem_active.mp hi (congrArg₂ F hh.1 hh.2)

theorem gate (P : Family A) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ j, v j ∈ S) :
    P.Budget S (applyGate o v) := by
  cases o with
  | const b => exact P.constant _ b
  | not => exact P.neg (hv 0)
  | and => exact P.binary (hv 0) (hv 1) Bool.and and_cases
  | or => exact P.binary (hv 0) (hv 1) Bool.or or_cases

theorem paid_inputs (P : Family A) : P.paid (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,⟨j,rfl⟩,he,hc⟩ := mem_paid.mp hi
  rcases hc with hh|hh
  · exact Screen.only he hh
  exact Screen.clean he hh.1

theorem outputs_inputs (P : Family A) : P.outputs (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨⟨j,rfl⟩,ht⟩ := mem_outputs.mp hf
  obtain ⟨i,hi⟩ := P.live _ ht
  exact Screen.clean hi (P.wrong _ ht)

end Family

end QGCT.Gap.Library.Arc
