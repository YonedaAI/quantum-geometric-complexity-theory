module

public import QGCT.Masking.QueryVectorSwitch

/-!
# One exceptional site suffices to coordinate three simultaneous sites
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

theorem majority (hd : d≤3) (flag : Fin d → Bool) :
    ∃ b : Bool, ∀ i, flag i ≠ b → ∀ t, flag t ≠ b → i = t := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun i => flag i = true)
  rw [card_univ,Fintype.card_fin] at h
  by_cases hh : #{i | flag i = true} ≤ 1
  · refine ⟨false, fun i hi t ht => card_le_one.mp hh _ ?_ _ ?_⟩
    · simp [Bool.eq_true_of_not_eq_false hi]
    simp [Bool.eq_true_of_not_eq_false ht]
  have hh' : #{i | ¬ flag i = true} ≤ 1 := by omega
  refine ⟨true, fun i hi t ht => card_le_one.mp hh' _ ?_ _ ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,hi⟩
  exact mem_filter.mpr ⟨mem_univ _,ht⟩

variable (J : Encoder n j)

theorem Encoder.exception (hd : d≤3) (xs : Fin d → BitString n)
    (flag : Fin d → Bool) (U : Payload j) :
    ∃ (b : Bool) (C : BitString n → BitString j),
      (∀ a z, J.Same a z → C a = C z) ∧
      ∀ a i, flag i ≠ b → C a = J.offset U (shift a (xs i)) := by
  obtain ⟨b,hb⟩ := majority hd flag
  by_cases hh : ∃ i, flag i ≠ b
  · obtain ⟨i,hi⟩ := hh
    refine ⟨b,fun a => J.offset U (shift a (xs i)),
      fun _ _ h => J.offset_same h _ _,fun a t ht => ?_⟩
    rw [hb i hi t ht]
  exact ⟨b,fun _ => origin j,fun _ _ _ => rfl,fun _ t ht => (hh ⟨t,ht⟩).elim⟩

/-- On each value of the final tag apply a permutation to the old
coordinates and use the unmodified old coordinates to shift the new word. -/
def controlled (e : BitString p → Equiv.Perm (BitString n))
    (C : BitString p → BitString n → BitString j) (a : BitString (n+(j+p))) :=
  glue (e (tag a) (old a)) (shift (C (tag a) (old a)) (aux a)) (tag a)

theorem controlled_injective (e : BitString p → Equiv.Perm (BitString n))
    (C : BitString p → BitString n → BitString j) : Function.Injective (controlled e C) := by
  intro a b he
  have ht := congrArg tag he
  have ha := congrArg old he
  have hz := congrArg aux he
  simp only [controlled,tag_glue] at ht
  simp only [controlled,old_glue,ht,Equiv.apply_eq_iff_eq] at ha
  simp only [controlled,aux_glue,ht,ha] at hz
  have he' := congrArg (shift (C (tag b) (old b))) hz
  rw [shift_twice,shift_twice] at he'
  exact (glue_unpack a).symm.trans (by rw [ht,ha,he',glue_unpack])

theorem bit_exception (a z d r c h x : Bool) (he : h≠r → c=x) :
    (((a ^^ (r && x)) ^^ (d ^^ (r && c))) ^^ (h && (z ^^ c))) =
      (((a ^^ (h && z)) ^^ (h && x)) ^^ d) := by
  decide +revert

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
