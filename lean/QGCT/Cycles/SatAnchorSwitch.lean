module

public import QGCT.Cycles.SatAnchorLanguage

/-!
# A row involution fixing every witness bit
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

def count (n : ℕ) := (n-79)/61

theorem count_width (k : ℕ) : count (width k) = k := by unfold count width; omega

def flip (j : ℕ) (z : List Bool) := z.modify j Bool.not

@[simp] theorem flip_length (j : ℕ) (z : List Bool) : (flip j z).length = z.length :=
  List.length_modify ..

theorem flip_twice (j : ℕ) (z : List Bool) : flip j (flip j z) = z := by
  rw [flip,flip,List.modify_modify_eq,show Bool.not ∘ Bool.not = id from by
    funext b; cases b <;> rfl,List.modify_id]

theorem flip_parity (j : ℕ) (z : List Bool) (hj : j < z.length) :
    parityBit (flip j z) = !parityBit z := by
  induction z generalizing j with
  | nil => simp at hj
  | cons b z ih =>
    cases j with
    | zero =>
      rw [show flip 0 (b :: z) = (!b)::z by rfl,parity_cons,parity_cons]
      cases b <;> cases parityBit z <;> rfl
    | succ j =>
      rw [show flip (j+1) (b :: z) = b::flip j z by rfl,parity_cons,parity_cons,
        ih j (Nat.lt_of_succ_lt_succ hj)]
      cases b <;> cases parityBit z <;> rfl

def move (j : ℕ) (x : List Bool) := pack (data x) (flip j (control x))

theorem move_pack (j : ℕ) (y z : List Bool) : move j (pack y z) = pack y (flip j z) := by
  rw [move,data_pack,control_pack]

variable {x w : List Bool}

theorem event_count (h : event B x w = true) : count x.length = (control x).length := by
  obtain ⟨y,z,v,rfl,hz,_⟩ := (event_iff ..).mp h
  rw [shape _ _ hz,count_width,control_pack,hz]

theorem event_move (j : ℕ) (h : event B x w = true) :
    event B (move j x) w = true ∧ (move j x).length = x.length ∧ move j (move j x) = x := by
  obtain ⟨y,z,v,rfl,hz,hv,rfl,he⟩ := (event_iff ..).mp h
  rw [move_pack,move_pack,flip_twice]
  exact ⟨(event_iff ..).mpr ⟨_,_,_,rfl,(flip_length ..).trans hz,hv,rfl,he⟩,
    by rw [pack_length,pack_length,flip_length],rfl⟩

theorem event_check (h : event B x w = true) :
    sat.check (x,w) = parityBit (control x) := by
  obtain ⟨y,z,v,rfl,hz,_,rfl,_⟩ := (event_iff ..).mp h
  rw [control_pack,carry,← hz,striped]

theorem moved_check (h : event B x w = true) {j : ℕ} (hj : j < count x.length) :
    sat.check (x,w) = (compare B).check (move j x,w) := by
  have hm := (event_move j h).1
  rw [event_count h] at hj
  rw [compare_check,event_check h,event_check hm,hm,move,control_pack,flip_parity _ _ hj]
  simp

def bits (x : List Bool) (h : x.length = n) : BitString n := fun i => x.get (i.cast h.symm)

theorem bits_word (x : List Bool) (h : x.length = n) : List.ofFn (bits x h) = x := by
  subst n
  exact List.ofFn_get _

def exchange (B : Description) (j : ℕ) (u : Pair n n) : Pair n n :=
  if h : event B (List.ofFn u.1) (List.ofFn u.2) then
    (bits (move j (List.ofFn u.1)) ((event_move j h).2.1.trans List.length_ofFn),u.2)
  else u

theorem exchange_snd (B : Description) (j : ℕ) (u : Pair n n) : (exchange B j u).2 = u.2 := by
  unfold exchange
  split <;> rfl

theorem exchange_word (j : ℕ) (u : Pair n n)
    (h : event B (List.ofFn u.1) (List.ofFn u.2) = true) :
    List.ofFn (exchange B j u).1 = move j (List.ofFn u.1) := by
  rw [exchange,dite_eq_left h]
  exact bits_word _ ((event_move j h).2.1.trans List.length_ofFn)

theorem exchange_idle (j : ℕ) (u : Pair n n)
    (h : event B (List.ofFn u.1) (List.ofFn u.2) ≠ true) :
    exchange B j u = u := by rw [exchange,dite_eq_right h]

theorem involution (B : Description) (j : ℕ) : Function.Involutive (exchange (n := n) B j) := by
  intro u
  by_cases h : event B (List.ofFn u.1) (List.ofFn u.2) = true
  · have he : event B (List.ofFn (exchange B j u).1) (List.ofFn (exchange B j u).2) = true := by
      rw [exchange_snd,exchange_word _ _ h]
      exact (event_move _ h).1
    apply Prod.ext
    · apply List.ofFn_injective
      rw [exchange_word _ _ he,exchange_word _ _ h]
      exact (event_move j h).2.2
    rw [exchange_snd,exchange_snd]
  rw [exchange_idle _ _ h,exchange_idle _ _ h]

theorem exchange_out (B : Description) {j : ℕ} (hj : j < count n) (u : Pair n n) :
    rows sat n u.1 u.2 = rows (compare B) n (exchange B j u).1 (exchange B j u).2 := by
  rw [rows,rows]
  by_cases h : event B (List.ofFn u.1) (List.ofFn u.2) = true
  · rw [exchange_snd,exchange_word _ _ h]
    exact moved_check h (by rw [List.length_ofFn]; exact hj)
  rw [exchange_idle _ _ h,compare_check,Bool.eq_false_iff.mpr h,Bool.xor_false]

end Anchor

end PrefixGeometry

end QGCT.Cycles
