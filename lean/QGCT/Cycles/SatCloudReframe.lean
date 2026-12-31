module

public import QGCT.Cycles.SatCloudRecurrence

/-!
# Lifting length-preserving maps across arbitrary raw frames

The final frame can be complete, unterminated or end with a dangling
tag. The transformation retains that exact ending. This permits an
involution on literal payloads to act on all raw formula words.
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

namespace Census

variable {x : Word} {T : Word → Word}

def edge (x : Word) := (x.drop (2*(undelimit x).length)).take 1

theorem tag_length (w : Word) : (QGCT.First.tag w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (QGCT.First.tag w).length + 1 + 1 = _
    rw [ih,List.length_cons]
    omega

theorem raw (x : Word) :
    x = QGCT.First.tag (undelimit x) ++ (edge x ++ dropDelimited x) := by
  match x with
  | [] | [true] | false::_ => rfl
  | true::b::w =>
    have he : edge (true::b::w) = edge w := by
      simp only [edge,undelimit_true_cons_cons,List.length_cons,Nat.mul_succ]
      rfl
    rw [he]
    exact congrArg (fun t => true::b::t) (raw w)

theorem edge_shape (x : Word) :
    edge x = [false] ∨ (dropDelimited x = [] ∧ (edge x = [] ∨ edge x = [true])) := by
  match x with
  | [] => exact Or.inr ⟨rfl,Or.inl rfl⟩
  | [true] => exact Or.inr ⟨rfl,Or.inr rfl⟩
  | false::_ => exact Or.inl rfl
  | true::b::w =>
    have he : edge (true::b::w) = edge w := by
      simp only [edge,undelimit_true_cons_cons,List.length_cons,Nat.mul_succ]
      rfl
    rw [he,dropDelimited_true_cons_cons]
    exact edge_shape w

theorem combine (x y w : Word) (hy : dropDelimited x = [] → y = []) :
    let v := QGCT.First.tag w ++ (edge x ++ y)
    undelimit v = w ∧ dropDelimited v = y ∧ edge v = edge x := by
  have ht : undelimit (edge x ++ y) = [] ∧ dropDelimited (edge x ++ y) = y ∧
      (edge x ++ y).take 1 = edge x := by
    rcases edge_shape x with he|⟨h,he|he⟩
    · rw [he]
      exact ⟨rfl,rfl,rfl⟩
    · rw [he,hy h]
      exact ⟨rfl,rfl,rfl⟩
    rw [he,hy h]
    exact ⟨rfl,rfl,rfl⟩
  have hh := QGCT.Deletion.tag_suffix w (edge x ++ y)
  have hu := hh.1.trans (by rw [ht.1,List.append_nil])
  refine ⟨hu,hh.2.trans ht.2.1,?_⟩
  rw [edge,hu,← tag_length,List.drop_left]
  exact ht.2.2

def lift (T : Word → Word) (x : Word) : Word :=
  if _h : x = [] then [] else
    QGCT.First.tag (T (undelimit x)) ++ (edge x ++ lift T (dropDelimited x))
termination_by x.length
decreasing_by exact length_dropDelimited_lt _h

theorem lift_nil (T : Word → Word) : lift T [] = [] := by rw [lift,dite_eq_left rfl]

theorem lift_cons (T : Word → Word) (h : x ≠ []) :
    lift T x = QGCT.First.tag (T (undelimit x)) ++ (edge x ++ lift T (dropDelimited x)) := by
  rw [lift,dite_eq_right h]

theorem lift_length (hT : ∀ w, (T w).length = w.length) (x : Word) :
    (lift T x).length = x.length := by
  by_cases h : x = []
  · rw [h,lift_nil]
  have hi := lift_length hT (dropDelimited x)
  rw [lift_cons T h,List.length_append,List.length_append,hi,tag_length,hT]
  have hh := congrArg List.length (raw x)
  rw [List.length_append,List.length_append,tag_length] at hh
  exact hh.symm
termination_by x.length
decreasing_by exact length_dropDelimited_lt h

theorem lift_head (T : Word → Word) (h : x ≠ []) :
    undelimit (lift T x) = T (undelimit x) ∧
      dropDelimited (lift T x) = lift T (dropDelimited x) ∧ edge (lift T x) = edge x := by
  rw [lift_cons T h]
  exact combine _ _ _ (fun he => by rw [he,lift_nil])

theorem lift_ne (hT : ∀ w, (T w).length = w.length) (h : x ≠ []) : lift T x ≠ [] := by
  intro he
  have hh := lift_length hT x
  rw [he,List.length_nil] at hh
  exact h (List.length_eq_zero_iff.mp hh.symm)

theorem lift_frames (hT : ∀ w, (T w).length = w.length) (x : Word) :
    frames (lift T x) = (frames x).map T := by
  by_cases h : x = []
  · rw [h,lift_nil,frames_nil,List.map_nil]
  obtain ⟨hu,hd,_⟩ := lift_head T h
  rw [frames_of_ne_nil (lift_ne hT h),hu,hd,frames_of_ne_nil h,
    lift_frames hT (dropDelimited x),List.map_cons]
termination_by x.length
decreasing_by exact length_dropDelimited_lt h

theorem lift_twice (hT : ∀ w, (T w).length = w.length) (hi : Function.Involutive T)
    (x : Word) : lift T (lift T x) = x := by
  by_cases h : x = []
  · rw [h,lift_nil,lift_nil]
  obtain ⟨hu,hd,hh⟩ := lift_head T h
  rw [lift_cons T (lift_ne hT h),hu,hd,hh,hi,lift_twice hT hi (dropDelimited x)]
  exact (raw x).symm
termination_by x.length
decreasing_by exact length_dropDelimited_lt h

theorem lift_fixed (T : Word → Word) (x : Word) :
    lift T x = x ↔ ∀ w ∈ frames x, T w = w := by
  by_cases h : x = []
  · simp [h,lift_nil]
  rw [frames_of_ne_nil h,List.forall_mem_cons]
  obtain ⟨hu,hd,_⟩ := lift_head T h
  constructor
  · intro he
    rw [he] at hu hd
    exact ⟨hu.symm,(lift_fixed T (dropDelimited x)).mp hd.symm⟩
  rintro ⟨h₁,h₂⟩
  rw [lift_cons T h,h₁,(lift_fixed T (dropDelimited x)).mpr h₂]
  exact (raw x).symm
termination_by x.length
decreasing_by all_goals exact length_dropDelimited_lt h

theorem packed_true (g : Word → Bool) (x : Word) :
    packed g x = true ↔ ∀ w ∈ frames x, g w = true := by
  unfold packed
  generalize frames x = l
  induction l with
  | nil => simp; rfl
  | cons w l ih =>
    rw [List.map_cons,List.prod_cons,Bool.mul_eq_and,Bool.and_eq_true,ih,List.forall_mem_cons]

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
