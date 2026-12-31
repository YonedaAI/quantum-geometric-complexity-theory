module

public import QGCT.Cycles.SatCloudGuardOrder

/-!
# An order window of width three at the leading scale

For r the bit length of the cloud cap, the largest Boolean degree
loss is between (1-o(1))r log₂ r and (3+o(1))r log₂ r. The upper
bound on the loss also applies with odd-faithful coefficients.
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

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

variable {A : Type*} [AddCommGroup A] {φ : Bool → A}

def room (r : ℕ) := overhead r + 8*r + 1

def gap (r : ℕ) := 3*r*r.size + r*(5*r.size.size + 40) + 16*r.size + 117

theorem gap_order (hf : OddFaithful φ) (hl : Low n k (φ ∘ f)) (h : Cap f n M)
    (hr : 1 ≤ r) (hs : M < 2^r) (hn : room r ≤ n) : n ≤ k + gap r := by
  by_cases hh : r.size.size+2 ≤ r.size
  · let a := Interpolate.cutWidth r
    have he : a+(r.size.size+1)=r.size := by unfold a Interpolate.cutWidth;omega
    have ha : 1 ≤ a := by omega
    have hb : a ≤ r.size := by omega
    have ht : 1 ≤ r.size.size := Nat.size_pos.mpr (by omega)
    have hw := Interpolate.cut_room (r := r) (by omega)
    have hg : 2^a*(8*a+11) ≤ 8*r := by
      have he' := Nat.mul_le_mul_left (2^a) (by omega : 8*a+11 ≤ 8*r.size)
      change 2^a * r.size < r at hw
      nlinarith only [he',hw]
    have hd : reserve a r.size r ≤ overhead r + 8*r := by
      unfold reserve overhead
      omega
    have hs' := guarded_order hf hl h ha hb (Nat.size_le.mp le_rfl) hs
      (by unfold room at hn;omega)
    have hu := hs'.trans (Nat.add_le_add_left hd _)
    unfold overhead margin extent at hu
    unfold gap
    nlinarith only [hu,congrArg (fun t => r*t) he]
  have hu := order hf hl h hr hs (by unfold room at hn;omega)
  unfold loss at hu
  unfold gap
  nlinarith only [hu,Nat.mul_le_mul_left r (by omega : r.size ≤ 5*r.size.size+26)]

theorem gap_cloud (hf : OddFaithful φ) (hl : Low n k (φ ∘ f))
    (hr : 1 ≤ r) (hn : room r ≤ n) (hk : k+gap r < n) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) := by
  by_contra hw
  have hc : Cap f n (2^r-1) := fun t C => by
    have ht : ¬ 2^r ≤ t := fun h => hw ⟨_,h,⟨C⟩⟩
    omega
  exact hk.not_ge (gap_order hf hl hc hr (Nat.sub_lt (by positivity) (by decide)) hn)

theorem degree_window (hs : r = M.size) (hr : r.size.size+1 ≤ r.size) (hn : room r ≤ n) :
    ∃ k, (∃ g : Word → Bool, Low n k g ∧ Cap g n M) ∧
      (∀ j, (∃ g : Word → Bool, Low n j g ∧ Cap g n M) → k ≤ j) ∧
      n ≤ k+gap r ∧ k+r*r.size ≤ n+r*(r.size.size+3) := by
  have hh : 1 ≤ r := by have := Nat.size_le_self r;omega
  have he : r*r.size ≤ n := by
    unfold room overhead margin extent at hn
    nlinarith only [hn,Nat.zero_le r.size,Nat.zero_le r,Nat.zero_le (r*r.size)]
  obtain ⟨k,⟨g,hg,hc⟩,hm,_,ht⟩ := Interpolate.degree_range hs hr he
  exact ⟨k,⟨g,hg,hc⟩,hm,gap_order odd_bool hg hc hh
    (by rw [hs];exact Nat.size_le.mp le_rfl) hn,ht⟩

open Filter

theorem eventually_room (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, room (a+n.size*d) ≤ n := by
  filter_upwards [eventually_available (a+a) (d+d)] with n hn
  have he : a+a+n.size*(d+d) = (a+n.size*d)+(a+n.size*d) := by ring
  rw [he] at hn
  let r := a+n.size*d
  change overhead (r+r) + 1 ≤ n at hn
  change room r ≤ n
  have ht : room r ≤ overhead (r+r)+1 := by
    unfold room overhead margin extent
    have hw : r.size ≤ (r+r).size := Nat.size_le.mpr
      ((Nat.le_add_right r r).trans_lt (Nat.size_le.mp le_rfl))
    nlinarith only [Nat.mul_le_mul_left (8*(r+2)) hw,Nat.zero_le (r*(r+r).size),Nat.zero_le r]
  exact ht.trans hn

theorem assisted (hf : OddFaithful φ) (h : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Low n k (φ ∘ f) →
      n ≤ k+gap (6+n.size*(2*d)) := by
  filter_upwards [eventually_room 6 (2*d)] with n hn
  intro k hl
  refine gap_order hf hl (fun _ C => C.bound h) (by omega) ?_ hn
  rw [show 6+n.size*(2*d) = sufficientPins n d-1 by unfold sufficientPins;ring_nf;omega]
  exact exceeds n d


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
