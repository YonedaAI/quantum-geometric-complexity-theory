module

public import QGCT.Consistency.Surround

/-!
# All four jointly sensitive values without any prescriptions

The same finite rows handle both possible orientations at
short distances. Two elementary words give the independent
bits at larger distances.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


theorem single_bit (a : Bool) :
    ∃ i x, i ≤ 2 ∧ x.length ≤ i+4 ∧ Fire x i 0 a := by
  cases a with
  | false => exact ⟨2,letters "100100",by decide,by decide,Fit.fire (by decide)⟩
  | true => exact ⟨0,letters "100",by decide,by decide,Fit.fire (by decide)⟩

theorem across (hd : d ≠ 0) (a b : Bool) :
    ∃ i x, i ≤ 9 ∧ x.length ≤ i+d+11 ∧ Fire x i d (a ^^ b) ∧ bit x i = a := by
  by_cases h : d ≤ 15
  · obtain ⟨i,x,hv,hb⟩ := (ready h (a ^^ b)).2 hd a
    exact ⟨i,x,hv.1,hv.2.2.1,hv.fire,hb⟩
  obtain ⟨i,x,h₁,h₂,hx⟩ := single_bit a
  obtain ⟨j,y,h₃,h₄,hy⟩ := single_bit b
  obtain ⟨z,hz,hg⟩ := flexible (n := i+d-x.length-j) (by omega)
  have he : i+d = (x ++ z).length+j := by rw [List.length_append]; omega
  refine ⟨i,x ++ z ++ y,by omega,?_,join (hx.before (clean hg)) hy (by omega) he⟩
  rw [List.length_append]
  omega

theorem all_bits (hd : d ≠ 0) (hm : p+17 ≤ i) (hn : i+d+19 ≤ q) (a b : Bool) :
    ∃ x : Word, p+x.length = q ∧ Fire x (i-p) d (a ^^ b) ∧ bit x (i-p) = a := by
  obtain ⟨l,x,hl,hx,hv,ha⟩ := across hd a b
  obtain ⟨u,hu,hh⟩ := flexible (n := i-p-l) (by omega)
  obtain ⟨v,hv',hg⟩ := flexible (n := q-p-u.length-x.length) (by omega)
  have hi := hv.bound
  refine ⟨u ++ x ++ v,?_,?_,?_⟩
  · rw [List.length_append,List.length_append]
    omega
  · rw [show i-p = u.length+l by omega]
    exact (hv.after (clean hh)).before (clean hg)
  rw [bit,List.getElem?_append_left (by rw [List.length_append]; omega :
    i-p < (u ++ x).length),List.getElem?_append_right (by omega : u.length ≤ i-p),
    show i-p-u.length = l by omega]
  exact ha

end QGCT.Consistency.LocalBits
