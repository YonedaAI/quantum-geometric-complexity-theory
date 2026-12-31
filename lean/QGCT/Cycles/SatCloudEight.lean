module

public import QGCT.Cycles.SatCloudNeedles

/-!
# A finite eight-ninths obstruction for one classical bit

Every r≥1 can be used as a separation budget. An upper bound k on
pointwise support order leaves a cloud of size 2^(r−1) provided
9k+8(r(8·size(r)+19)+228)<8n.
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


variable {b t : ℕ} {A : Type*} [Ring A]

theorem Supported.needles (h : Supported A (extent b r p q t) k f)
    (hb : 1 ≤ b) (hr : r ≤ 2^b) (hr' : 1 ≤ r) (hk : k < 8*t) :
    Nonempty (Cloud f (extent b r p q t) (2^(r-1))) := by
  cases r with
  | zero => omega
  | succ r =>
    refine (needle_separated hb hr).mono_cloud (fun u => ?_)
    obtain ⟨F,hF⟩ := needle_isolated b p q t u hk
    have hd := (h _ (needle_length u hr) (needle_yes u hb)).dark hF
    rwa [needle_length _ hr] at hd

def pinCost (r : ℕ) := r*(8*r.size+19)
def tileCount (n r : ℕ) := (n - pinCost r - 220)/9

theorem fill_tiles (hn : pinCost r + 220 ≤ n) :
    ∃ p q, extent r.size r p q (tileCount n r) = n := by
  have hh : 9*tileCount n r ≤ n - pinCost r - 220 := Nat.mul_div_le ..
  obtain ⟨p,q,he⟩ := fill (a := n - pinCost r - 30 - 9*tileCount n r) (by omega)
  refine ⟨p,q,?_⟩
  unfold extent span gapLength
  unfold gapLength at he
  change pinCost r + (11*(p+1)+19*(q+1)) + 9*tileCount n r = n
  omega

theorem Supported.eight_cloud (h : Supported A n k f) (hr : 1 ≤ r)
    (hk : 9*k+8*(pinCost r+228) < 8*n) :
    Nonempty (Cloud f n (2^(r-1))) := by
  obtain ⟨p,q,he⟩ := fill_tiles (r := r) (n := n) (by omega)
  have hf : Supported A (extent r.size r p q (tileCount n r)) k f := he.symm ▸ h
  have hb : 1 ≤ r.size := Nat.lt_size.mpr (by simpa)
  have hd : k < 8*tileCount n r := by unfold tileCount;omega
  have hc := hf.needles hb (Nat.size_le.mp le_rfl).le hr hd
  rwa [he] at hc

def sufficientPins (n d : ℕ) := 7+n.size*(d*2)

theorem exceeds (n d : ℕ) :
    36*(n+1)^(d*2) < 2^(sufficientPins n d-1) := by
  rw [show sufficientPins n d-1 = 6+n.size*(d*2) by unfold sufficientPins;omega,
    pow_add,pow_mul 2 n.size]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show n+1 ≤ 2^n.size from Nat.size_le.mp le_rfl) (d*2))).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by decide : 36 < (2:ℕ)^6) (by positivity))

theorem assisted_eight (ha : Assisted f d) (h : Supported A n k f) :
    8*n ≤ 9*k+8*(pinCost (sufficientPins n d)+228) := by
  by_contra! he
  obtain ⟨C⟩ := h.eight_cloud (r := sufficientPins n d) (by unfold sufficientPins;omega) he
  exact (exceeds n d).not_ge (C.bound ha)

theorem adaptive_eight [Nontrivial A] (ha : Assisted f d) (h : Adaptive A n f k) :
    8*n ≤ 9*k+8*(pinCost (sufficientPins n d)+228) :=
  assisted_eight ha h.supported


end CloudGeometry

end QGCT.Cycles
