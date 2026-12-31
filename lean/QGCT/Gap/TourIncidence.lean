module

public import QGCT.Gap.TourSlots

/-!
# Partial incidence matchings for set systems

Specialize the incidence min-max result to hyperedges
represented directly by their vertex sets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

variable {F : Finset (Finset (Fin n))} {A B I J : Finset (Fin n)}

abbrev touch (F : Finset (Finset (Fin n))) := Slots.touch id F
abbrev weight (F : Finset (Finset (Fin n))) := Slots.weight id F
abbrev minimum (F : Finset (Finset (Fin n))) := Slots.minimum id F
abbrev Matching (F : Finset (Finset (Fin n))) := Slots.Matching id F

theorem minimum_le (F : Finset (Finset (Fin n))) (I : Finset (Fin n)) : minimum F ≤ weight F I :=
  Slots.minimum_le id F I

theorem minimum_spec (F : Finset (Finset (Fin n))) : ∃ I, weight F I = minimum F :=
  Slots.minimum_spec id F

theorem minimum_bound (F : Finset (Finset (Fin n))) : minimum F ≤ n :=
  Slots.minimum_bound id F

theorem matching (F : Finset (Finset (Fin n))) : ∃ M : Matching F, M.chosen.card = minimum F :=
  Slots.matching id F

end QGCT.Gap.Library.Tournament
