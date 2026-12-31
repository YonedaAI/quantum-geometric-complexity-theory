module

public import QGCT.Cycles.SatAnchorFrob

/-!
# A parsimonious restriction on known SAT-negative words

On the all-zero controls the comparison has precisely the witnesses of
the embedded description. Restricting a fixed comparison also reproduces
the entire original prefix grid entry for entry.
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

theorem blank_false (y w : List Bool) : sat.check (blank y,w) = false := by
  rw [Bool.eq_false_iff,ne_eq,blank,sat_check,pack,cnfDecoder.decode_enc,SAT.verifier]
  intro h
  have := ((formula_truth _ _ _).mp h).2.2.2
  simp at this

theorem exact_witness (B : Description) (y w : List Bool) :
    (compare B).check (blank y,w) = true ↔
      ∃ v : List Bool, v.length = y.length ∧ B.check (y,v) = true ∧ w = carry y.length v := by
  rw [compare_check,blank_false,Bool.false_xor,event_iff]
  constructor
  · rintro ⟨u,z,v,hx,_,hv,rfl,he⟩
    have hy : y = u := ((pack_injective ..).mp hx).1
    exact ⟨v,hy.symm ▸ hv,hy.symm ▸ he,by rw [hy]⟩
  rintro ⟨v,hv,he,rfl⟩
  exact ⟨y,List.replicate y.length false,v,rfl,List.length_replicate,hv,rfl,he⟩

def payloadLength : Polynomial ℕ := Polynomial.C 79 + Polynomial.C 61 * Polynomial.X

theorem payload_eval (k : ℕ) : payloadLength.eval k = width k := by
  simp [payloadLength,width]

def pull (D : Description) : Description where
  length := payloadLength
  check p := D.check (blank p.1,p.2)
  efficient := D.efficient.comp ((blank_time.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _))

theorem pull_mem (hD : D.length = Polynomial.X) (y : List Bool) :
    y ∈ (pull D).language ↔ blank y ∈ D.language := by
  rw [Description.accepts,Description.accepts,hD,Polynomial.eval_X,blank_length]
  change (∃ w : List Bool, w.length = payloadLength.eval y.length ∧ _) ↔ _
  rw [payload_eval]
  rfl

theorem empty_pull : (pull sat).language = (∅ : Set (List Bool)) :=
  Set.ext fun y => (pull_mem sat_length y).trans (iff_of_false (blank_no _) (by simp))

theorem recovered (hB : B.length = Polynomial.X) : (pull (compare B)).language = B.language :=
  Set.ext fun y => (pull_mem (compare_length _) y).trans (blank_iff hB y)

theorem copy_grid (hB : B.length = Polynomial.X) (K : Type*) [Field K] (c m : ℕ) :
    grid (pull (compare B)) c m K = grid B c m K := by
  ext i j
  rw [QGCT.Prefix.entry,QGCT.Prefix.entry]
  rw [Degree.prefix_equal (D := pull (compare B)) (E := B)
    (fun _ _ => by rw [recovered hB])]

theorem lift_count (hB : B.length = Polynomial.X) (y : List Bool) :
    Phase.count ((compare B).test (blank y)) = Phase.count (B.test y) := by
  have hv (v : B.Witness y) : (List.ofFn v).length = y.length := by
    rw [List.length_ofFn,hB,Polynomial.eval_X]
  have hx : (compare B).length.eval (blank y).length = width y.length := by
    rw [compare_length,Polynomial.eval_X,blank_length]
  let f : B.Witness y → (compare B).Witness (blank y) := fun v =>
    bits (carry y.length (List.ofFn v)) ((carry_length _ _ (hv v)).trans hx.symm)
  have hf (v : B.Witness y) : List.ofFn (f v) = carry y.length (List.ofFn v) :=
    bits_word _ ((carry_length _ _ (hv v)).trans hx.symm)
  have hi (v : B.Witness y) : extract y.length (List.ofFn (f v)) = List.ofFn v := by
    rw [hf,extract_carry _ _ (hv v)]
  unfold Phase.count
  symm
  apply card_bij (fun v _ => f v)
  · intro v h
    exact mem_filter.mpr ⟨mem_univ _,(exact_witness ..).mpr
      ⟨_,hv v,(mem_filter.mp h).2,hf v⟩⟩
  · intro v _ v' _ he
    apply List.ofFn_injective
    exact (hi v).symm.trans ((congrArg (fun z => extract y.length (List.ofFn z)) he).trans (hi v'))
  intro w hw
  obtain ⟨v,hl,he,hc⟩ := (exact_witness ..).mp (mem_filter.mp hw).2
  have hs : v.length = B.length.eval y.length := by rw [hB,Polynomial.eval_X,hl]
  let u : B.Witness y := bits v hs
  have hu : List.ofFn u = v := bits_word _ hs
  refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [Description.test,hu]
    exact he
  apply List.ofFn_injective
  rw [hf,hu,hc]

theorem lift_rank (hB : B.length = Polynomial.X) (y : List Bool) :
    (1 - ((compare B).phase (blank y)).val).rank = (1 - (B.phase y).val).rank := by
  rw [Description.phase_eq,Description.phase_eq,Phase.rank_difference,Phase.rank_difference]
  exact lift_count hB _

theorem reference_zero (y : List Bool) : (1 - (sat.phase (blank y)).val).rank = 0 :=
  Nat.eq_zero_of_not_pos (mt (sat.mem_iff_rank _).mpr (blank_no y))

end Anchor

end PrefixGeometry

end QGCT.Cycles
