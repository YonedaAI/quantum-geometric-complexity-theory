module

public import QGCT.Cycles.SatCloudFragment

/-!
# Exact reconstruction of a raw formula across its cut

The pending outer and inner frames cross only when the corresponding
concatenation is nonempty. For the pending variable, one stored sign
bit after a delimiter is sufficient even at malformed boundaries.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

open QGCT.Deletion (tag_suffix)
open Census (edge_shape raw)

theorem Head.tail_eq (H : Head x) : H.tail.head?.toList = H.tail := by
  rcases H.ending with h|h <;> rw [h] <;> rfl

def present (a : Bool) (x : Word) := a || decide (x ≠ [])
def single {α : Type*} (b : Bool) (v : α) : List α := if b then [v] else []

theorem Head.expand (H : Head x) (y : Word) :
    frames (x ++ y) = frames H.done ++
      single (present (decide (H.rest ≠ [])) (H.tail ++ y))
        (H.rest ++ undelimit (H.tail ++ y)) ++ frames (dropDelimited (H.tail ++ y)) := by
  have hs : x ++ y = H.done ++ (QGCT.First.tag H.rest ++ (H.tail ++ y)) := by
    exact (congrArg (· ++ y) H.shape).trans (by rw [List.append_assoc,List.append_assoc])
  rw [hs,H.aligned,List.append_assoc]
  by_cases hn : QGCT.First.tag H.rest ++ (H.tail ++ y) = []
  · have hh := List.append_eq_nil_iff.mp hn
    have hu : H.rest = [] := by
      exact (QGCT.First.unpack _).symm.trans (congrArg undelimit hh.1)
    simp [hu,hh.2,present,single,frames_nil,QGCT.First.tag]
  have he : present (decide (H.rest ≠ [])) (H.tail ++ y) = true := by
    by_cases h : H.rest = []
    · have hv : H.tail ++ y ≠ [] := by simpa [h,QGCT.First.tag] using hn
      simp [present,hv]
    simp [present,h]
  rw [frames_of_ne_nil hn,(tag_suffix ..).1,(tag_suffix ..).2,he]
  rfl

theorem map_single {α β : Type*} (g : α → β) (v : α) (b : Bool) :
    (single b v).map g = single b (g v) := by cases b <;> rfl

theorem Head.formula_eq (H : Head x) (y : Word) :
    formula (x ++ y) = formula H.done ++
      single (present (decide (H.rest ≠ [])) (H.tail ++ y))
        (clause (H.rest ++ undelimit (H.tail ++ y))) ++ formula (dropDelimited (H.tail ++ y)) := by
  simp only [parse,H.expand,List.map_append,map_single]

theorem Head.clause_eq (H : Head x) (y : Word) :
    clause (x ++ y) = clause H.done ++
      single (present (decide (H.rest ≠ [])) (H.tail ++ y))
        (lit (H.rest ++ undelimit (H.tail ++ y))) ++ clause (dropDelimited (H.tail ++ y)) := by
  simp only [clause,H.expand,List.map_append,map_single]

def splice (D v : Word) := (Census.edge D).head?.toList ++
  ((dropDelimited D).head?.toList ++ v)

theorem cut_tail (D v : Word) :
    lit (Census.edge D ++ (dropDelimited D ++ v)) = lit (splice D v) := by
  unfold splice
  rcases edge_shape D with he|⟨hd,he|he⟩
  · rw [he]
    cases dropDelimited D <;> rfl
  · rw [he,hd];rfl
  rw [he,hd]
  rfl

theorem lit_eq (D v : Word) :
    lit (D ++ v) = (ofBits (undelimit D ++ undelimit (splice D v)), (lit (splice D v)).2) := by
  have h := raw D
  have hw := cut_tail D v
  have hu : undelimit (Census.edge D ++ (dropDelimited D ++ v)) = undelimit (splice D v) := by
    unfold splice
    rcases edge_shape D with he|⟨hd,he|he⟩
    · rw [he];rfl
    · rw [he,hd];rfl
    rw [he,hd];rfl
  nth_rw 1 [h]
  rw [List.append_assoc,List.append_assoc,← hw,← hu]
  simp only [lit,Decoder.pair,Decoder.nat,(tag_suffix ..).1,(tag_suffix ..).2]

abbrev Flags := Bool × Bool × Bool

def flags (m : Mode) (y : Word) : Flags :=
  (present m.1 (outer m y),present m.2.1 (inner m y),(lit (ending m y)).2)

def join (X Y : Content) (F : Flags) : CNF ℕ :=
  X.closed ++ single F.1 (X.pending ++
    single F.2.1 (ofBits (X.digits ++ Y.digits),F.2.2) ++ Y.pending) ++ Y.closed

theorem join_eq (x y : Word) :
    formula (x ++ y) = join (left x) (right (mode x) y) (flags (mode x) y) := by
  rw [(head x).formula_eq y,(head (head x).rest).clause_eq,lit_eq]
  simp only [join,flags,right,left,mode,outer,inner,ending,Head.tail_eq,splice]


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
