module

public import QGCT.Centered.Thresholds

/-!
# One lap bit suffices when the requested pool is fixed
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity QGCT.Cycles
variable {α Λ I J : Type*} {t : ℕ}

variable [NeZero t]

open QGCT.Cycles.Laps

/-- The last coordinate is the disjunction of all visible marks at the row.
Only its vanishing matters at a fixed position. -/
def flag (T : Fin t → Set α) (S : Set α) (x : Fin t × Bool) : Fin t × Bool :=
  (x.1, if S ⊆ T x.1 then false else x.2)

variable {T : Fin t → Set α} {S : Set α}

theorem flag_splice (a : Fin t) (h : S ⊆ T a) (x : Fin t × Bool) :
    flag T S (roll x) = flag T S (splice a x) := by
  unfold splice
  split
  · rename_i ha
    simp [flag, ha, h]
  rfl

def flagLong (h : ∀ i, ¬ S ⊆ T i) :
    PhaseCycle (flag T S) (flag T S ∘ roll) (2*t) :=
  phaseOfRows (2*t) (Nat.mul_pos (by decide) (NeZero.pos t)) roll place
    place (fun _ => ()) (fun _ => rfl)
    (by intro i; simp [flag,h])
    place_lt roll_place (fun _ => rfl) (fun _ _ he _ => place_injective he)

def flagShort (a : Fin t) (h : S ⊆ T a) :
    PhaseCycle (flag T S) (flag T S ∘ roll) t :=
  phaseOfRows _ (NeZero.pos _) (splice a) (fun x => x.1.val)
    (fun x => x.1.val) (side a) (flag_splice a h) (fun _ => rfl)
    (fun x => x.1.isLt) (splice_place a) (splice_side a) (splice_injective a)

theorem flag_phase (M : Prop) (h : ¬ M ↔ ∃ i, S ⊆ T i) :
    Nonempty (PhaseCycle (flag T S) (flag T S ∘ roll) (if M then 2*t else t)) := by
  split
  · rename_i hm
    exact ⟨flagLong (fun i hi => h.mpr ⟨i,hi⟩ hm)⟩
  rename_i hm
  obtain ⟨i,hi⟩ := h.mp hm
  exact ⟨flagShort i hi⟩
end QGCT.Centered
