module

public import QGCT.Cycles.SatAnchorRows

/-!
# Explicit parity probes retaining the original raw bit labels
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

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

open QGCT.Langlands.Arithmetic

variable {k : ℕ}

def cmark (i : Fin k) : Coordinates (width k) (width k) := inputMark (controlSite i)
def dmark (i : Fin k) : Coordinates (width k) (width k) := inputMark (dataSite i)
def wmark (i : Fin k) : Coordinates (width k) (width k) := some (.inr (witnessSite i))

theorem cmark_injective : Function.Injective (@cmark k) := by
  intro i j he
  simp only [cmark,inputMark,Option.some.injEq,Sum.inl.injEq] at he
  exact controlSite_injective he

theorem dmark_injective : Function.Injective (@dmark k) := by
  intro i j he
  simp only [dmark,inputMark,Option.some.injEq,Sum.inl.injEq] at he
  exact dataSite_injective he

theorem wmark_injective : Function.Injective (@wmark k) := by
  intro i j he
  simp only [wmark,Option.some.injEq,Sum.inr.injEq] at he
  exact witnessSite_injective he

def probe (R S T : Finset (Fin k)) : Finset (Coordinates (width k) (width k)) :=
  insert none ((R.image cmark ∪ S.image dmark) ∪ T.image wmark)

theorem c_d (R S : Finset (Fin k)) : Disjoint (R.image cmark) (S.image dmark) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨p,_,rfl⟩ := mem_image.mp hi
  obtain ⟨q,_,he⟩ := mem_image.mp hj
  simp only [cmark,dmark,inputMark,Option.some.injEq,Sum.inl.injEq] at he
  exact apart p q he.symm

theorem cd_w (R S T : Finset (Fin k)) :
    Disjoint (R.image cmark ∪ S.image dmark) (T.image wmark) := by
  simp [Finset.disjoint_left,cmark,dmark,wmark,inputMark]

theorem no_out (R S T : Finset (Fin k)) :
    none ∉ (R.image cmark ∪ S.image dmark) ∪ T.image wmark := by
  simp [cmark,dmark,wmark,inputMark]

theorem probe_card (R S T : Finset (Fin k)) :
    (probe R S T).card = R.card + S.card + T.card + 1 := by
  rw [probe,card_insert_of_notMem (no_out R S T),card_union_of_disjoint (cd_w R S T),
    card_union_of_disjoint (c_d R S),card_image_of_injective _ cmark_injective,
    card_image_of_injective _ dmark_injective,card_image_of_injective _ wmark_injective]

theorem probe_walsh (D : Description) (u : Triple k) (R S T : Finset (Fin k)) :
    walsh (label (rows D (width k)) (encoded u)) (probe R S T) =
    phaseSign (rows D (width k) (encoded u).1 (encoded u).2) *
      ((walsh u.1 R * walsh u.2.1 S) * walsh u.2.2 T) := by
  rw [walsh,probe,prod_insert (no_out R S T),prod_union (cd_w R S T),prod_union (c_d R S),
    prod_image cmark_injective.injOn,prod_image dmark_injective.injOn,prod_image wmark_injective.injOn]
  simp only [cmark,dmark,wmark,inputMark,label,encoded_control,encoded_data,encoded_witness,walsh]

theorem character_step (u : Triple k) (R S T : Finset (Fin k)) :
    walsh (label (rows sat (width k)) (encoded u)) (probe R S T) =
      (walsh u.1 univ * walsh u.1 R) * (walsh u.2.1 S * walsh u.2.2 T) := by
  rw [probe_walsh,encoded_sat,phase_parity]
  ring

theorem probe_change (B : Description) (u : Triple k) (hu : u.2 ∈ positives B k)
    (R S T : Finset (Fin k)) :
    walsh (label (rows sat (width k)) (encoded u)) (probe R S T) -
      walsh (label (rows (compare B) (width k)) (encoded u)) (probe R S T) =
      2 * (walsh u.1 univ * walsh u.1 R) * (walsh u.2.1 S * walsh u.2.2 T) := by
  have he : rows (compare B) (width k) (encoded u).1 (encoded u).2 =
      !(rows sat (width k) (encoded u).1 (encoded u).2) := by
    rw [rows,rows,compare_check,encoded_event,show rows B k u.2.1 u.2.2 = true
      from (mem_filter.mp hu).2]
    simp
  rw [probe_walsh,probe_walsh,he,flip_phase,encoded_sat,phase_parity]
  ring

end Anchor

end PrefixGeometry

end QGCT.Cycles
