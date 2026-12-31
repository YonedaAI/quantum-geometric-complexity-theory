module

public import QGCT.Cycles.SatCloudDark

/-!
# Independent dark directions in a delimited prefix

Switch off an outer data pair by replacing it with two false bits. The
first such edit ends the current frame and starts an empty one, regardless
of any later edits. Every raw position depends on at most one switch.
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


def switches (u : BitString d) (i : ℕ) := if h : i < d then u ⟨i,h⟩ else true

def on (d : ℕ) : BitString d := fun _ => true

theorem switches_layout (a : ℕ) : Unary (fun u : BitString (k+1) => switches u a) := by
  by_cases h : a < k+1
  · exact ⟨⟨a,h⟩,fun u v he => by simpa [switches,h] using he⟩
  exact ⟨0,fun u v _ => by simp [switches,h]⟩

def switched (u : BitString d) : ℕ → Word → Word
  | _, [] => [false]
  | a, b :: t => switches u a :: (switches u a && b) :: switched u (a+1) t

theorem switched_length (u : BitString d) (a : ℕ) (w : Word) :
    (switched u a w).length = 2*w.length+1 := by
  induction w generalizing a with
  | nil => rfl
  | cons b t ih => rw [switched, List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem switched_layout (a k : ℕ) (w : Word) :
    Layout (fun u : BitString (k+1) => switched u a w) := by
  induction w generalizing a with
  | nil => exact constant_layout [false] k
  | cons b t ih =>
    let H := fun u : BitString (k+1) => [switches u a,switches u a && b]
    have ht : Layout H := by
      obtain ⟨j,hj⟩ := switches_layout (k := k) a
      exact fun p => ⟨j,fun u v he => by simp [H,hj u v he]⟩
    exact append_layout ht (ih (a+1)) (n := 2) (fun _ => rfl)

theorem switched_on (a d : ℕ) (w : Word) :
    switched (on d) a w = delimit w := by
  induction w generalizing a with
  | nil => rfl
  | cons b t ih => simp [switched,switches,on,ih]

theorem switched_drop (u : BitString d) (a : ℕ) (w y : Word) :
    dropDelimited (switched u a w ++ y) = y ∨
      [] ∈ frames (dropDelimited (switched u a w ++ y)) := by
  induction w generalizing a with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    by_cases h : switches u a = true
    · simpa [switched,h] using ih (a+1)
    simp only [switched,Bool.eq_false_iff.mpr h,List.cons_append,dropDelimited_false_cons]
    exact Or.inr (PrefixGeometry.empty_frame _)

theorem switched_dark (u : BitString d) {i : ℕ} (hu : switches u i = false)
    (a : ℕ) (w y : Word) (hl : a ≤ i) (hh : i < a+w.length) :
    [] ∈ frames (dropDelimited (switched u a w ++ y)) := by
  induction w generalizing a with
  | nil => simp at hh;omega
  | cons b t ih =>
    by_cases h : switches u a = true
    · have ha : a ≠ i := by intro he; rw [he,hu] at h;contradiction
      rw [List.length_cons] at hh
      simpa [switched,h] using ih (a+1) (by omega) (by omega)
    simp only [switched,Bool.eq_false_iff.mpr h,List.cons_append,dropDelimited_false_cons]
    exact PrefixGeometry.empty_frame _


def capacity (W : List Word) := (W.map List.length).sum

def network (u : BitString d) : ℕ → List Word → Word → Word
  | _, [], x => x
  | a, w :: W, x => switched u a w ++ network u (a+w.length) W x

theorem network_length (u : BitString d) (a : ℕ) (W : List Word) (x : Word) :
    (network u a W x).length = 2*capacity W + W.length + x.length := by
  induction W generalizing a with
  | nil => simp [network,capacity]
  | cons w W ih =>
    rw [network,List.length_append,switched_length,ih,List.length_cons]
    simp only [capacity,List.map_cons,List.sum_cons]
    omega

theorem network_layout (a k : ℕ) (W : List Word) (x : Word) :
    Layout (fun u : BitString (k+1) => network u a W x) := by
  induction W generalizing a with
  | nil => exact constant_layout x k
  | cons w W ih =>
    exact append_layout (switched_layout a k w) (ih (a+w.length))
      (n := 2*w.length+1) (fun u => switched_length u a w)

theorem network_on (a d : ℕ) (W : List Word) (x : Word) :
    network (on d) a W x = W.flatMap delimit ++ x := by
  induction W generalizing a with
  | nil => rfl
  | cons w W ih => simp only [network,switched_on,ih,List.flatMap_cons,List.append_assoc]

theorem network_dark (u : BitString d) {i : ℕ} (hu : switches u i = false)
    (a : ℕ) (W : List Word) (x : Word) (hl : a ≤ i) (hh : i < a+capacity W) :
    [] ∈ frames (network u a W x) := by
  induction W generalizing a with
  | nil => simp [capacity] at hh;omega
  | cons w W ih =>
    have hn : network u a (w :: W) x ≠ [] := by
      intro he
      have := network_length u a (w :: W) x
      rw [he,List.length_nil,List.length_cons] at this
      omega
    rw [frames_of_ne_nil hn,network]
    apply List.mem_cons_of_mem
    by_cases hi : i < a+w.length
    · exact switched_dark u hu a w _ hl hi
    rcases switched_drop u a w (network u (a+w.length) W x) with he|he
    · rw [he]
      rw [show capacity (w :: W) = w.length + capacity W by simp [capacity]] at hh
      exact ih (a+w.length) (by omega) (by omega)
    exact he

def Isolated (F : BitString d → Word) (x : Word) :=
  Layout F ∧ (∀ u, (F u).length = x.length) ∧ F (on d) = x ∧
    ∀ u, u ≠ on d → F u ∉ sat.language

theorem network_isolated (W : List Word) (x : Word) (h : k < capacity W) :
    Isolated (fun u : BitString (k+1) => network u 0 W x) (W.flatMap delimit ++ x) := by
  refine ⟨network_layout 0 k W x,fun u => ?_,network_on ..,fun u hu => ?_⟩
  · rw [← network_on 0 (k+1) W x,network_length,network_length]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hs : switches u i.val = false := by
    rw [switches,dite_eq_left i.isLt]
    exact Bool.eq_false_iff.mpr hi
  rw [Description.accepts]
  rintro ⟨w,_,hw⟩
  exact Bool.false_ne_true ((PrefixGeometry.rejected (network_dark u hs 0 W x
    (Nat.zero_le _) (by omega)) w).symm.trans hw)

def payload (m j i : ℕ) :=
  delimit (delimit (BitString.lowBits m i ++ [true]) ++ [j.testBit i])

theorem tag_isolated (x : Word) (j : ℕ) (h : k < x.length * (4*x.length+9)) :
    ∃ F : BitString (k+1) → Word, Isolated F (QGCT.Relay.tag x j) := by
  let W := (List.range x.length).map (payload x.length j)
  have he : QGCT.Relay.tag x j = W.flatMap delimit ++ x := by
    rw [tag,fields,List.flatMap_map]
    rfl
  have hl (s : List ℕ) : capacity (s.map (payload x.length j)) =
      s.length * (4*x.length+9) := by
    induction s with
    | nil => simp [capacity]
    | cons a s ih =>
      rw [List.map_cons,show capacity (payload x.length j a :: s.map (payload x.length j)) =
          (payload x.length j a).length + capacity (s.map (payload x.length j)) by simp [capacity],
          ih,List.length_cons,add_mul,one_mul,add_comm]
      simp [payload]
      omega
  rw [he]
  exact ⟨_,network_isolated W x (by rw [hl,List.length_range];exact h)⟩

end CloudGeometry

end QGCT.Cycles
