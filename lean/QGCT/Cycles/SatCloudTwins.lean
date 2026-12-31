module

public import QGCT.Cycles.SatCloudDet

/-!
# Many same-color partners at one fixed corner of the raw square

There are only three negative corners and two colors. The same pair
of controls and the same raw suffix work across all selected rows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Control

namespace Square

structure Twins (f : Word → Bool) (n b r t : ℕ) (j : Fin q) (x : Word) where
  fit : q*(r+1) ≤ 2^b
  room : x.length + space b r ≤ n
  fresh : j ∉ collisions b (r+1) q x
  positive : x ∈ sat.language
  vector : Fin t ↪ BitString r
  direction : Fin 3
  color : Bool
  common : ∀ i, readout f b n j (vector i) x false false = color ∧
    readout f b n j (vector i) x (flipAt direction).1 (flipAt direction).2 = color

variable {j : Fin q} {x : Word}

def Twins.yes (T : Twins f n b r t j x) (i : Fin t) :=
  box b n j (T.vector i) x false false

def Twins.no (T : Twins f n b r t j x) (i : Fin t) :=
  box b n j (T.vector i) x (flipAt T.direction).1 (flipAt T.direction).2

theorem Twins.light (T : Twins f n b r t j x) (i : Fin t) :
    T.yes i ∈ sat.language :=
  (box_fresh _ _ _ T.fresh).mpr ⟨rfl,rfl,T.positive⟩

theorem Twins.dark (T : Twins f n b r t j x) (i : Fin t) :
    T.no i ∉ sat.language := by
  intro h
  obtain ⟨hu,hv,_⟩ := (box_fresh _ _ _ T.fresh).mp h
  exact flip_nonzero T.direction (Prod.ext hu hv)

theorem Twins.separated (T : Twins f n b r t j x) : Separated T.yes n :=
  ⟨fun _ => box_length j _ _ _ _ T.fit T.room,T.light,
    fun _ _ _ hi hj => T.vector.injective (ctrl_disjoint (block_inj ..) (block_inj ..) hi hj)⟩

theorem Twins.no_inj (T : Twins f n b r t j x) : Function.Injective T.no :=
  fun _ _ h => T.vector.injective (box_injective T.fit T.room T.fresh T.positive h)

theorem Twins.yes_inj (T : Twins f n b r t j x) : Function.Injective T.yes :=
  fun _ _ h => T.vector.injective (box_injective T.fit T.room T.fresh T.positive h)

theorem Twins.valid (T : Twins f n b r t j x) (hx : Canonical x) (i : Fin t) :
    Canonical (T.yes i) ∧ Canonical (T.no i) :=
  ⟨box_valid _ _ _ _ _ _ hx,box_valid _ _ _ _ _ _ hx⟩

theorem Twins.edits (T : Twins f n b r t j x) :
    offset b r < last n x ∧
      ((∀ i, T.no i = toggle (T.yes i) (offset b r)) ∨
       (∀ i, T.no i = toggle (T.yes i) (last n x)) ∨
       (∀ i, T.no i = toggle (toggle (T.yes i) (offset b r)) (last n x))) := by
  refine ⟨positions T.room,?_⟩
  have hm : T.direction = 0 ∨ T.direction = 1 ∨ T.direction = 2 := by
    generalize T.direction = d
    fin_cases d <;> decide
  rcases hm with he|he|he
  · left
    intro i
    rw [no,yes,he,box_first n j _ _ _ _ T.fit]
    rfl
  · right;left
    intro i
    rw [no,yes,he,box_last _ _ _ _ _ T.fit T.room]
    rfl
  right;right
  intro i
  rw [no,yes,he,box_first n j _ _ _ _ T.fit,box_last _ _ _ _ _ T.fit T.room]
  rfl

def Twins.cloud (T : Twins f n b r t j x) (ht : 0 < t) : Cloud f n t where
  base := T.no ⟨0,ht⟩
  sample := T.yes
  base_length := box_length j _ _ _ _ T.fit T.room
  sample_length := T.separated.lengths
  dark := T.dark _
  light := T.light
  same i := (T.common i).1.trans (T.common _).2.symm
  orthogonal := T.separated.disjoint

theorem many_twins {M : ℕ} (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (hx : x ∈ sat.language)
    (he : 6*M < (defects f b n r j x).card) :
    ∃ t > M, Nonempty (Twins f n b r t j x) := by
  obtain ⟨a,ha⟩ := defect_large he
  let S := shared f b n r j x a
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact ⟨_,ha,⟨⟨hb,hn,hj,hx,⟨fun i => (e i).val,fun _ _ hh => e.injective (Subtype.ext hh)⟩,
    a.1,a.2,fun i => (mem_filter.mp (e i).property).2⟩⟩⟩

end Square

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
