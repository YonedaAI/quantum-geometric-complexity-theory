module

public import QGCT.Cycles.SatCloudInterpolation

/-!
# Two-sided bounds for arbitrary-coordinate Boolean degree

At cap M of bit length r the best possible deficit from full order
lies between (1-o(1)) r log₂ r and (8+o(1)) r log₂ r. This bound
concerns unrestricted binary labels with bounded clouds.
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

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {M : ℕ}

def cutWidth (r : ℕ) := r.size-r.size.size-1

theorem cut_room (hr : r.size.size+1 ≤ r.size) :
    2^(cutWidth r) * r.size < r := by
  calc
    _ < 2^(cutWidth r)*2^r.size.size := Nat.mul_lt_mul_of_pos_left
      (Nat.size_le.mp le_rfl) (by positivity)
    _ = 2^(r.size-1) := by rw [← pow_add];unfold cutWidth;congr 1;omega
    _ ≤ r := Nat.lt_size.mp (by omega)

theorem budget (hr : r.size.size+1 ≤ r.size) : 2^(cutWidth r)+1 ≤ r := by
  have he := Nat.mul_le_mul_left (2^(cutWidth r)) (by omega : 1 ≤ r.size)
  rw [mul_one] at he
  exact he.trans_lt (cut_room hr)

theorem deficit (hr : r.size.size+1 ≤ r.size) :
    r*r.size ≤ cutWidth r*(r-(2^(cutWidth r)+1)) + r*(r.size.size+3) := by
  let a := cutWidth r
  have ht : a+(r.size.size+1) = r.size := by unfold a cutWidth;omega
  have hb : a*2^a ≤ r := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : a ≤ r.size)).trans (cut_room hr).le
  have hs : a ≤ r := (by omega : a ≤ r.size).trans (Nat.size_le_self r)
  have hd : r-(2^a+1)+(2^a+1) = r := Nat.sub_add_cancel (budget hr)
  change r*r.size ≤ a*(r-(2^a+1)) + r*(r.size.size+3)
  nlinarith only [congrArg (fun t => r*t) ht,congrArg (fun t => a*t) hd,hb,hs]

theorem reduced (n : ℕ) (hs : r = M.size) (hr : r.size.size+1 ≤ r.size) :
    ∃ k, (∃ g : Word → Bool, Low n k g ∧ Cap g n M) ∧
      k = n-cutWidth r*(r-(2^(cutWidth r)+1)) := by
  let a := cutWidth r
  have hb := budget hr
  have hh : 2^(2^a+(r-(2^a+1))) ≤ M := Nat.lt_size.mp (by unfold a;omega)
  exact ⟨_,reduced_degree a _ n hh,rfl⟩

theorem degree_range (hs : r = M.size) (hr : r.size.size+1 ≤ r.size)
    (hn : r*r.size ≤ n) :
    ∃ k, (∃ g : Word → Bool, Low n k g ∧ Cap g n M) ∧
      (∀ j, (∃ g : Word → Bool, Low n j g ∧ Cap g n M) → k ≤ j) ∧
      n ≤ k+overhead r ∧ k+r*r.size ≤ n+r*(r.size.size+3) := by
  obtain ⟨u,hu,he⟩ := reduced n hs hr
  have h : ∃ k, ∃ g : Word → Bool, Low n k g ∧ Cap g n M := ⟨_,hu⟩
  have hm := Nat.find_spec h
  obtain ⟨g,hg,hc⟩ := hm
  have ht : 1 ≤ r := by have := Nat.size_le_self r;omega
  refine ⟨Nat.find h,⟨g,hg,hc⟩,fun _ h' => Nat.find_min' h h',?_,?_⟩
  · exact cap_order odd_bool hg hc ht (by rw [hs];exact Nat.size_le.mp le_rfl)
  have hw := Nat.find_min' h hu
  have hd := deficit hr
  omega


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
