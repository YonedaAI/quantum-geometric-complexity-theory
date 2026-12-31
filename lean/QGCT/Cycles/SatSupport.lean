module

public import QGCT.Cycles.SatCube

/-!
# Forbidden coordinate patterns of the fixed SAT decoder

Three consecutive zero bits force an empty outer frame. Neither a truncated
final frame nor an arbitrary alignment of the run can avoid that clause.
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

open Cslib.Logic.PL

theorem empty_frame (l : List Bool) : [] ∈ frames (false :: l) := by
  rw [frames_of_ne_nil (by simp)]
  simp

theorem after_run (a b : List Bool) :
    [] ∈ frames (dropDelimited (a ++ false :: false :: false :: b)) := by
  match a with
  | [] => exact empty_frame _
  | false :: l =>
    change [] ∈ frames (l ++ false :: false :: false :: b)
    rw [frames_of_ne_nil (by simp)]
    exact List.mem_cons_of_mem _ (after_run l b)
  | [true] => exact empty_frame _
  | true :: _ :: l => exact after_run l b

theorem run_reject (a b : List Bool) :
    [] ∈ frames (a ++ false :: false :: false :: b) := by
  rw [frames_of_ne_nil (by simp)]
  exact List.mem_cons_of_mem _ (after_run a b)

theorem rejected {x : List Bool} (h : [] ∈ frames x) (w : List Bool) :
    sat.check (x,w) = false := by
  have hc : [] ∈ cnfDecoder.decode x := by
    change [] ∈ (frames x).map _
    apply List.mem_map.mpr
    refine ⟨[], h, ?_⟩
    change (frames []).map _ = []
    rw [frames_nil]
    rfl
  rw [sat_check, SAT.verifier, Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff]
  intro he
  simpa using he [] hc

/-- The table contains every binary input and witness of the prescribed length. -/
def rows (D : Description) (n : ℕ) : Predicate n n :=
  fun x w => D.check (List.ofFn x,List.ofFn w)

theorem short_accepts {D : Description} (hd : D.length = Polynomial.X)
    (x : BitString n) :
    List.ofFn x ∈ D.language ↔ ∃ w, rows D n x w = true := by
  rw [Description.accepts, hd, Polynomial.eval_X, List.length_ofFn]
  constructor
  · rintro ⟨w, hw, he⟩
    have aux (m : ℕ) (hm : w.length = m) :
        ∃ v : BitString m, D.check (List.ofFn x,List.ofFn v) = true := by
      subst m
      exact ⟨w.get, by simpa using he⟩
    exact aux _ hw
  rintro ⟨w,hw⟩
  exact ⟨List.ofFn w,List.length_ofFn,hw⟩

theorem leading_false (x : BitString (n+1)) (hx : x 0 = false) (w : BitString (n+1)) :
    rows sat (n+1) x w = false := by
  unfold rows
  rw [List.ofFn_succ, hx]
  exact rejected (empty_frame _) _

def coordinate (i : Fin ((n-1)/3)) (j : Fin 3) : Fin n :=
  ⟨1+3*i.val+j.val, by omega⟩

def block (i : Fin ((n-1)/3)) : Finset (Fin n) :=
  univ.image (coordinate (n := n) i)

theorem card_block (i : Fin ((n-1)/3)) : (block (n := n) i).card = 3 := by
  have h : Function.Injective (coordinate (n := n) i) := by
    intro a b he
    have := congrArg Fin.val he
    simp only [coordinate] at this
    omega
  simp [block, Finset.card_image_of_injective _ h]

theorem run_of_block (i : Fin ((n-1)/3)) (x : BitString n)
    (h : ∀ j ∈ block (n := n) i, x j = false) :
    [] ∈ frames (List.ofFn x) := by
  let a := 1+3*i.val
  have h0 : a < (List.ofFn x).length := by rw [List.length_ofFn]; omega
  have h1 : a+1 < (List.ofFn x).length := by rw [List.length_ofFn]; omega
  have h2 : a+2 < (List.ofFn x).length := by rw [List.length_ofFn]; omega
  have hz (j : Fin 3) : x (coordinate i j) = false :=
    h _ (mem_image_of_mem _ (mem_univ j))
  have hrun : List.ofFn x = (List.ofFn x).take a ++ false :: false :: false ::
      (List.ofFn x).drop (a+3) := by
    conv_lhs => rw [← List.take_append_drop a (List.ofFn x)]
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
      List.drop_eq_getElem_cons h2, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]
    rw [show x ⟨a,_⟩ = false from hz 0, show x ⟨a+1,_⟩ = false from hz 1,
      show x ⟨a+2,_⟩ = false from hz 2]
  rw [hrun]
  exact run_reject _ _

theorem sat_support (i : Fin ((n-1)/3)) (x w : BitString n)
    (hz : ∀ j ∈ block (n := n) i, x j = false) : rows sat n x w = false :=
  rejected (run_of_block i x hz) _

end PrefixGeometry

end QGCT.Cycles
