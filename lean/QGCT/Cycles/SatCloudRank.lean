module

public import QGCT.Cycles.SatCloudCut

/-!
# Exponential rank transfer to any bounded-cloud label

After accounting for the shorter pin prefix and canonical padding,
every eligible split contains the corresponding identity submatrix
in the table testing equality with the common negative label.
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

variable (K : Type*) [Field K]

def oriented (f : Word → Bool) (n : ℕ) := truth f (f (blank n))

theorem cap_rank (h : Cap f n M) (hs : M < 2^r) (hr : r < 2^b) (hd : b < d)
    (hk : r*(8*b+19)+8*d+639 ≤ k) (hm : 8*d+639 ≤ n-k) :
    2^d ≤ (reject K (oriented f n) n k).rank := by
  have ht : (r+1)*(8*b+19)+24 ≤ n := by rw [add_mul,one_mul];omega
  have hc := (h.uniform_first hr ht hs).1
  obtain ⟨z,hz⟩ := h.law (by omega) hc (first r) (by simpa [BitString] using hs)
  obtain ⟨u,v,he⟩ := identity K hz hr.le hd hk hm
  have hh := Matrix.rank_submatrix_le_of_finite_width (reject K (oriented f n) n k) u v
  unfold oriented at hh
  rw [he,Matrix.rank_one,Fintype.card_fin] at hh
  exact hh

theorem both_ranks (h : Cap f n M) (hs : M < 2^r) (hr : r < 2^b) (hd : b < d)
    (hk : r*(8*b+19)+8*d+639 ≤ k) (hm : 8*d+639 ≤ n-k) :
    2^d ≤ (accept K (oriented f n) n k).rank + 1 :=
  (cap_rank K h hs hr hd hk hm).trans (QGCT.Catalog.Split.accept_rank K _ _ _)

theorem rank_cloud (hr : r < 2^b) (hd : b < d)
    (hk : r*(8*b+19)+8*d+639 ≤ k) (hm : 8*d+639 ≤ n-k)
    (he : (reject K (oriented f n) n k).rank < 2^d) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) := by
  by_contra hw
  have hc : Cap f n (2^r-1) := fun t C => by
    have ht : ¬ 2^r ≤ t := fun h => hw ⟨_,h,⟨C⟩⟩
    omega
  exact he.not_ge (cap_rank K hc (Nat.sub_lt (by positivity) (by decide)) hr hd hk hm)

def exponent (n r : ℕ) := (n/2 - (pinCost r+639))/8

theorem balanced_rank (h : Cap f n M) (hs : M < 2^r)
    (hn : pinCost r + 8*(r.size+1) + 639 ≤ n/2) :
    2^(exponent n r) ≤ (reject K (oriented f n) n (n/2)).rank := by
  have hr : r < 2^r.size := Nat.size_le.mp le_rfl
  unfold exponent
  apply cap_rank K h hs hr
  · omega
  · unfold pinCost at *
    omega
  omega


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
