module

public import QGCT.Cycles.Junction

/-!
# Variable components stay separated during every linear transfer
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}
variable {R : Rules α V Q} {b : V → Bool} {q r : Q} {v : V} {c e t : Bool}
  {x : Rail V Q} {d : Option V}

variable {K : Type*} [Field K] [Fintype V] [Fintype Q]
abbrev Data (V Q K : Type*) := Rail V Q → Wire V Q → K
variable {u w z : Data V Q K} {L : List Q}

def Separated (u : Data V Q K) :=
  ∀ v t i, i≠v → u (branch v t) (.inl i)=0

def Live (b : V → Bool) (u : Data V Q K) :=
  ∀ v, u (branch v (b v)) (.inl v)≠0

def Ready (q : Q) (u : Data V Q K) :=
  (∀ d v, u (port q d false) (.inl v)=0) ∧ (∀ d i, u (port q d true) i=0)

def Quiet (q : Q) (c : Bool) (u : Data V Q K) :=
  ∀ d v, u (port q d c) (.inl v)=0

theorem tap_quiet (h : Mix S (tap R q c) u w)
    (hh : r≠q ∨ t≠c) (hu : Quiet r t u) : Quiet r t w := by
  intro d v
  apply h.vanish
  intro x he
  rw [tap_still (hh.imp_right Or.inl) he]
  exact hu d v

theorem tap_ready (h : Mix S (tap R q c) u w) (hr : r≠q) (hu : Ready r u) :
    Ready r w := by
  refine ⟨tap_quiet h (.inl hr) hu.1,?_⟩
  intro d i
  apply h.vanish
  intro x he
  rw [tap_still (.inl hr) he]
  exact hu.2 d i

theorem tap_preserves_zero (h : Mix S (tap R q c) u w) (hu : Quiet q c u)
    {i : V} (hz : u (branch v t) (.inl i)=0) : w (branch v t) (.inl i)=0 := by
  apply h.vanish
  intro x he
  rcases tap_into_branch he with rfl|⟨rfl,_⟩
  · exact hz
  exact hu _ _

theorem tap_separated (h : Mix S (tap R q c) u w)
    (hu : Quiet q c u) (hs : Separated u) : Separated w :=
  fun v t i hi => tap_preserves_zero h hu (hs v t i hi)

theorem tap_live (h : Mix S (tap R q c) u w) (hu : Quiet q c u) (hw : Live b w) :
    Live b u := fun v hz => hw v (tap_preserves_zero h hu hz)

end Checks

end Switching

end QGCT.Cycles
