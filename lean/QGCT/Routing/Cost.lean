module

public import QGCT.Routing.Channels

/-!
# The rank overhead for local channels is either zero or one
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype J] (B : Checks I n J)

def spanLength (u n v : ℕ) := (n+2) * ((u + u) + u*(n*v))

theorem channels_length :
    (channels B).length = spanLength (Fintype.card I) n (Fintype.card J) := by
  simp [channels,passes_length,sweep,Port,spanLength]

def net := program (channels B) start finish

def costBase (u n v : ℕ) := (2*spanLength u n v+1)*(2 + u*(n+1)+1)

theorem base_eq :
    base (channels B) = costBase (Fintype.card I) n (Fintype.card J) := by
  rw [base,channels_length]
  simp [Track,costBase]

theorem row_count :
    Fintype.card (Switching.Row (bridge (channels B) finish)) =
      (2*spanLength (Fintype.card I) n (Fintype.card J)+2) *
        (2 + Fintype.card I*(n+1)+1) := by
  rw [row_card,channels_length]
  simp [Track]

theorem net_minimum (K : Type*) [Field K] :
    IsLeast (ranks K (net B) Set.univ)
      (costBase (Fintype.card I) n (Fintype.card J) + if Valid B then 0 else 1) := by
  have he := bridge_minimum (channels B) start finish K Set.univ
  simpa only [validity,base_eq,net] using he
end QGCT.Routing
