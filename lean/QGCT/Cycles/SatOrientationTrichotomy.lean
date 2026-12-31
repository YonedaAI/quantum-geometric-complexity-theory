module

public import QGCT.Cycles.SatOrientationDegrees
public import CslibFrontier.Computability.Complexity.Classes.Ladner

/-!
# Consequences for uniform prefix rank and polynomial many-one degree

The intermediate example is conditional on the indicated inequality
of complexity classes. The polynomial and NP-complete examples are
unconditional, without claiming that their classes differ.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Filter
variable {L E G : Set (List Bool)} {b : ℕ}

theorem Both.of_not_poly (h : L ∉ P encBits) : Both L := by
  constructor
  · by_contra! hn
    have he : L = ∅ := Set.eq_empty_iff_forall_notMem.mpr hn
    exact h (he.symm ▸ empty_mem_P)
  by_contra! hn
  exact h ⟨fun _ => true,.const _,fun x => iff_of_true (hn x) rfl⟩

theorem SameDegree.poly (h : SameDegree L E) : L ∈ P encBits ↔ E ∈ P encBits :=
  ⟨h.2.mem_P,h.1.mem_P⟩

theorem SameDegree.nonuniform (h : SameDegree L E) :
    L ∈ PPolyOn encBits ↔ E ∈ PPolyOn encBits :=
  ⟨h.2.mem_PPolyOn,h.1.mem_PPolyOn⟩

theorem SameDegree.complete (h : SameDegree L E) :
    NPComplete encBits L ↔ NPComplete encBits E :=
  ⟨fun hl => ⟨h.2.mem_NP hl.1,hl.2.trans h.1⟩,fun he => ⟨h.1.mem_NP he.1,he.2.trans h.2⟩⟩

theorem Realizes.rank_limit (h : Realizes b D L E G) (K : Type*) [Field K] :
    Tendsto (fun m => (grid D m m K).rank) atTop atTop ↔ L ∉ P encBits :=
  (QGCT.Prefix.rank_limit D K).trans (not_congr h.degree.poly.symm)

def Shared (b : ℕ) (D : Description) (E G : Set (List Bool)) :=
  Keeps (fun _ => false) b D ∧ stamp b ⁻¹' (D.language : Set (List Bool)) = E ∧ Tracks D G b

theorem Realizes.shared (h : Realizes b D L E G) : Shared b D E G :=
  ⟨h.keeps,h.prescribed,h.tracks⟩

theorem polynomial_side (b : ℕ) (hE : E ∈ P encBits) (hG : G ∈ P encBits) :
    ∃ D, Shared b D E G ∧ Bounded D := by
  obtain ⟨D,hd,hk,ht,hc⟩ := dense_lift b hE hG
  exact ⟨D,⟨hk,hc,ht⟩,hd⟩

theorem complete_side (b : ℕ) (hE : E ∈ P encBits) (hG : G ∈ P encBits) :
    ∃ D, Shared b D E G ∧ NPComplete encBits D.language ∧
      (∀ (K : Type) [Field K], Tendsto (fun m => (grid D m m K).rank) atTop atTop ↔
        YonedaAI.UniformGoal) := by
  have hs : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  have hb : Both sat.language := by
    have hk : Keeps (fun _ => false) 0 sat :=
      ⟨sat_length,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,
        fun _ _ _ => rfl,fun _ _ _ => ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩⟩
    exact hk.both
  obtain ⟨D,h⟩ := all_degrees b hs.1 hb hE hG
  exact ⟨D,h.shared,h.degree.complete.mp hs,fun K _ => (h.rank_limit K).trans uniform_sat.symm⟩

theorem intermediate_side (b : ℕ) (hE : E ∈ P encBits) (hG : G ∈ P encBits) :
    YonedaAI.UniformGoal ↔
      ∃ D, Shared b D E G ∧ ¬ NPComplete encBits D.language ∧
        ∀ (K : Type) [Field K], Tendsto (fun m => (grid D m m K).rank) atTop atTop := by
  constructor
  · intro hn
    obtain ⟨L,hl,hp,hc⟩ := Ladner.exists_NP_not_P_not_npComplete
      (show P encBits ≠ NP encBits from hn)
    obtain ⟨D,h⟩ := all_degrees b hl (Both.of_not_poly hp) hE hG
    exact ⟨D,h.shared,mt h.degree.complete.mpr hc,fun K _ => (h.rank_limit K).mpr hp⟩
  rintro ⟨D,_,_,ht⟩ he
  have hp := (QGCT.Prefix.rank_limit D ℚ).mp (ht ℚ)
  exact hp (by rw [he];exact D.in_NP)

end Orientation

end PrefixGeometry

end QGCT.Cycles
