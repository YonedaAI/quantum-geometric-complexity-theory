module

public import QGCT.Cycles.SatOrientationLimit

/-!
# A polynomially recognized negative family including a canonical embedding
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

open QGCT.Catalog.Split (Singletons)
open Anchor (data data_time blank blank_no blank_time blank_length)

def emptyClause (x : List Bool) : Bool :=
  (cnfDecoder.decode x).any fun c => c == []

theorem emptyClause_time : Legal emptyClause := by
  apply ComputableInPolyTime.comp (f := fun φ : CNF ℕ => φ.any fun c => c == [])
    _ cnfDecoder.computableInPolyTime
  unfold encCNF
  fun_prop

theorem emptyClause_iff (x : List Bool) : emptyClause x = true ↔ [] ∈ cnfDecoder.decode x := by
  simp [emptyClause]

theorem emptyClause_reject {x : List Bool} (h : emptyClause x = true) (w : List Bool) :
    sat.check (x,w) = false := by
  rw [sat_check,SAT.verifier,Bool.eq_false_iff,ne_eq,CNF.eval_eq_true_iff]
  intro he
  simpa using he [] ((emptyClause_iff x).mp h)

theorem emptyClause_marked (u v : List Bool) : emptyClause (u ++ marker ++ v) = true := by
  rw [emptyClause_iff]
  change [] ∈ (frames _).map _
  have hx : [] ∈ frames (u ++ marker ++ v) := by
    rw [List.append_assoc]
    exact run_reject u (delimit mixed ++ v)
  exact List.mem_map.mpr ⟨[],hx,by change (frames []).map _ = []; rw [frames_nil]; rfl⟩

theorem emptyClause_blank (y : List Bool) : emptyClause (blank y) = false := by
  have hs (z : List Bool) : [] ∉ Anchor.run z := by
    intro h
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp h
    cases c <;> simp [Anchor.block] at hc
  rw [Bool.eq_false_iff,ne_eq,emptyClause_iff,blank,Anchor.pack,cnfDecoder.decode_enc]
  simp [Anchor.formula,Anchor.signs,Anchor.start,hs]

def originalNo (x : List Bool) := x == blank (data x)

theorem originalNo_time : Legal originalNo :=
  ComputableInPolyTime.id'.beq (blank_time.comp data_time)

theorem originalNo_blank (y : List Bool) : originalNo (blank y) = true := by
  simp [originalNo,blank,Anchor.data_pack]

theorem originalNo_marked (u v : List Bool) : originalNo (u ++ marker ++ v) = false := by
  rw [Bool.eq_false_iff,ne_eq,originalNo,beq_iff_eq]
  intro he
  have h := emptyClause_marked u v
  rw [he,emptyClause_blank] at h
  contradiction

def negative (x : List Bool) := emptyClause x || originalNo x

theorem negative_time : Legal negative :=
  ComputableInPolyTime.bool_or.comp (emptyClause_time.prod originalNo_time)

theorem negative_no {x : List Bool} (hx : negative x = true) : x ∉ sat.language := by
  rw [negative,Bool.or_eq_true,originalNo,beq_iff_eq] at hx
  rcases hx with h|he
  · rw [Description.accepts]
    rintro ⟨w,_,hw⟩
    exact Bool.false_ne_true ((emptyClause_reject h w).symm.trans hw)
  rw [he]
  exact blank_no _

def stamp (b : ℕ) (y : List Bool) := blank (List.replicate (b+1) false ++ y)

def readStamp (b : ℕ) (x : List Bool) := (data x).drop (b+1)

theorem read_stamp (b : ℕ) (y : List Bool) : readStamp b (stamp b y) = y := by
  simp [readStamp,stamp,blank,Anchor.data_pack]

theorem stamp_time (b : ℕ) : ComputableInPolyTime (stamp b) encBits encBits := by
  exact blank_time.comp (ComputableInPolyTime.bitsAppend
    (.const (List.replicate (b+1) false)) .id')

theorem readStamp_time (b : ℕ) : ComputableInPolyTime (readStamp b) encBits encBits :=
  ComputableInPolyTime.bitsDropWithInput data_time (.const _)

theorem stamp_no (b : ℕ) (y : List Bool) : stamp b y ∉ sat.language := blank_no _

theorem stamp_length (b : ℕ) (y : List Bool) :
    (stamp b y).length = 79+61*(b+1+y.length) := by
  rw [stamp,blank_length,Anchor.width,List.length_append,List.length_replicate]

theorem stamp_not_single (b : ℕ) (y : List Bool) :
    ¬ Singletons (cnfDecoder.decode (stamp b y)) := by
  rw [stamp,blank,Anchor.pack,cnfDecoder.decode_enc]
  let l := Anchor.signs true (List.replicate (b+1) false ++ y)
  intro hs
  have hh : (0,true) = (0,false) := hs l (by simp [Anchor.formula,l]) _ (List.mem_cons_self ..)
    _ (by simp [l,Anchor.signs,List.replicate_succ])
  exact Bool.false_ne_true (congrArg Prod.snd hh.symm)

end Orientation

end PrefixGeometry

end QGCT.Cycles
