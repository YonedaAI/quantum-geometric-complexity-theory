module

public import QGCT.Prefix.Words

/-!
# Finite local tests of a single clocked machine over a complete length prefix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

abbrev Request := Input m × Option (ProofBits D m)
def request := (Fintype.equivFin (Request D m)).symm

def exam : Checks (Fin c) (Fintype.card (Request D m)) (ProofBits D m) :=
  fun i j w =>
    let t := request D m j
    inspect (pIndexed (i.val,word m t.1)) (verify D m t.1) t.2 w

theorem matches_iff (i : Fin c) : (∀ j, ∃ w, exam D c m i j w = true) ↔ Matches D m i.val := by
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := includes m x hx
    change pIndexed (i.val,word m z) = true ↔ _
    rw [verifies,← Routing.sound]
    intro y
    obtain ⟨j,hj⟩ := (request D m).surjective (z,y)
    simpa [exam,hj] using h j
  intro h j
  let z := request D m j
  have he : pIndexed (i.val,word m z.1) = true ↔ ∃ w, verify D m z.1 w = true :=
    (h (word m z.1) (bounded m z.1)).trans (verifies D m z.1)
  exact (Routing.sound _ _).mpr he z.2

def network := channels (exam D c m)

theorem decision :
    finish ∈ reach Set.univ (network D c m) {start} ↔ Fits D c m := by
  rw [network,validity]
  exact exists_congr (matches_iff D c m)
end QGCT.Prefix
