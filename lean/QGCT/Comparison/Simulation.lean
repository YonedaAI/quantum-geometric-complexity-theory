module

public import QGCT.Comparison.Threshold
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# A polynomial-time projection on the full record space

The original decider need only halt. Both simulations must have
halted within the record's unary clock before either port is
permitted to output one. There is no polynomial bound on how long
a record a comparison of the source words may require.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open Turing.MultiTapeTM.Universal

structure Decides (i : ℕ) (A : Set Word) : Prop where
  total : ∀ x, ∀ᶠ t in atTop, (runIndexed i x t).2 = true
  sound : ∀ x t, (runIndexed i x t).2 = true →
    ((runIndexed i x t).1 = [eBit true] ↔ x ∈ A)

variable {A : Set Word} {i : ℕ}

theorem indexed (ha : IsDecidable A encBits) : ∃ i, Decides i A := by
  obtain ⟨t,s,h⟩ := ha
  obtain ⟨g,⟨k,State,hf,tm,htm⟩,hg⟩ := decidableInTimeAndSpace_iff.mp h
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨i,_,hi⟩ := exists_index_ge (desc eS eBit tm) 0
  refine ⟨i,?_,?_⟩
  · intro x
    filter_upwards [eventually_ge_atTop (t x)] with n hn
    have hh : (tm.runFrom (tm.initCfg x) n).state = none := ((htm x).runFrom_of_le hn).1
    simp only [runIndexed,hi,universal_desc,Option.isNone_iff_eq_none,hh]
  intro x n
  rw [runIndexed,hi,universal_desc]
  simp only [Option.isNone_iff_eq_none]
  intro hh
  have ho : (tm.runFrom (tm.initCfg x) (max (t x) n)).output = [g x] :=
    ((htm x).runFrom_of_le (le_max_left _ _)).2
  rw [runFrom_eq_of_halt _ _ (le_max_right _ _) hh] at ho
  rw [ho,hg x]
  simp [eBit.injective.eq_iff]

def done (i : ℕ) (w : Word) :=
  (runIndexed i (left w) (time w)).2 && (runIndexed i (right w) (time w)).2

def bit (i : ℕ) (w : Word) :=
  done i w.tail && decide ((runIndexed i (src w) (time w.tail)).1 = [eBit true])

def mask (i : ℕ) := {w | bit i w = true}

theorem bit_poly (i : ℕ) : ComputableInPolyTime (bit i) encBits encBool := by
  have hp := src_poly
  polytime [bit,done,left,right,time]

theorem mask_poly (i : ℕ) : mask i ∈ P encBits := mem_P.mpr ⟨_,bit_poly i,fun _ => Iff.rfl⟩

theorem Decides.reports (hi : Decides i A) {w : Word} (h : done i w = true) :
    Comparison.reports A (detect (mask i)) w := by
  have he (b : Bool) : (detect (mask i)).value (b :: w) = (detect A).value (src (b :: w)) := by
    have ht : (runIndexed i (src (b :: w)) (time w)).2 = true := by
      rw [done,Bool.and_eq_true] at h
      cases b
      · rw [src_false]; exact h.1
      rw [src_true]; exact h.2
    simp only [detect_value,mask,Set.mem_ofPred_eq,bit,List.tail_cons,Bool.and_eq_true,
      h,true_and,decide_eq_true_eq,hi.sound _ _ ht]
  rw [Comparison.reports,he,he,src_false,src_true]
  exact ⟨Response.faithful_indicator A _,Response.faithful_indicator A _⟩

theorem Decides.reliable (hi : Decides i A) : Reliable A (detect (mask i)) := by
  constructor
  · intro w
    by_cases h : done i w = true
    · exact Or.inr (hi.reports h)
    left
    simp [detect_value,mask,bit,h]
  intro x y k
  filter_upwards [hi.total x,hi.total y] with t hx hy
  apply hi.reports
  simp [done,hx,hy]

theorem polynomial_reading (ha : IsDecidable A encBits) :
    ∃ R ∈ P encBits, Reliable A (detect R) := by
  obtain ⟨i,hi⟩ := indexed ha
  exact ⟨mask i,mask_poly _,hi.reliable⟩

end QGCT.Comparison
