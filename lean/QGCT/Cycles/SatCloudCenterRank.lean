module

public import QGCT.Cycles.SatCloudCenter

/-!
# The rank obstruction at every split, including those through the pins

For a cloud cap below 2^r, one pattern works for all choices of the
outside names and every legal split. The leading triangular profile
of the logarithmic ranks survives with only its peak clipped.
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

namespace Center
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}


def overhead (r : ℕ) := pinCost r + 8*r.size + 620

def radius (n r : ℕ) := (n-overhead r)/2

def span (n r k : ℕ) := min (depth n k) (radius n r)

theorem law (hf : Cap f n M) (hs : M < 2^r) (hn : overhead r ≤ n) :
    ∃ z, Law f n (f (blank n)) (tail r) z := by
  have h : r+1 ≤ 2^r.size := Nat.size_le.mp le_rfl
  have hh : (r+1)*(8*r.size+19)+24 ≤ n := by
    unfold overhead pinCost at hn
    rw [add_mul,one_mul]
    omega
  exact hf.law (by omega) (hf.uniform_first h hh hs).1 _ (by simpa [BitString])

theorem full_rank (K : Type*) [Field K] (hf : Cap f n M) (hs : M < 2^r)
    (hd : r.size ≠ d) (hv : 8*d+19 ≤ span n r k) :
    2^d ≤ (reject K (oriented f n) n k).rank := by
  unfold span radius at hv
  have hn : overhead r ≤ n := by omega
  obtain ⟨z,hz⟩ := law hf hs hn
  have hr : r < 2^r.size := Nat.size_le.mp le_rfl
  obtain ⟨u,v,he⟩ := identity K hz hr.le hd (k := k) (by omega)
    (by unfold overhead pinCost at *;omega)
  have ht := Matrix.rank_submatrix_le_of_finite_width (reject K (oriented f n) n k) u v
  unfold oriented at ht
  rw [he,Matrix.rank_one,Fintype.card_fin] at ht
  exact ht

theorem all_rank (K : Type*) [Field K] (hf : Cap f n M) (hs : M < 2^r)
    (hv : 8*d+27 ≤ span n r k) :
    2^d ≤ (reject K (oriented f n) n k).rank := by
  by_cases hd : r.size = d
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ d)).trans
      (full_rank K hf hs (by omega) (by omega))
  exact full_rank K hf hs hd (by omega)

theorem power (hφ : Function.Injective φ) (hf : Cap f n M) (hs : M < 2^r)
    (hv : 8*d+35 ≤ span n r k) :
    2^d ≤ (slice (φ ∘ f) k (n-k)).rank := by
  have he := (all_rank K hf hs (d := d+1) (k := k) (by omega)).trans (scalar_rank hφ _ _ _ _)
  rw [pow_succ] at he
  omega

theorem estimate (hη : η.Calibrated) (hφ : Function.Injective φ)
    (hf : Cap f n M) (hs : M < 2^r) (k : ℕ) :
    (span n r k : ℝ) ≤ 8*η.pay (slice (φ ∘ f) k (n-k)).rank + 42 := by
  by_cases hv : 35 ≤ span n r k
  · let d := (span n r k-35)/8
    have hh := power hφ hf hs (d := d) (k := k) (by unfold d;omega)
    have ht : (d:ℝ) ≤ η.pay (slice (φ ∘ f) k (n-k)).rank :=
      (hη _).symm.le.trans (η.mono hh)
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8)) 42)
    exact_mod_cast (show span n r k ≤ 8*d+42 by unfold d;omega)
  have he : (span n r k : ℝ) ≤ 42 := by exact_mod_cast (show span n r k ≤ 42 by omega)
  exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (η.nonneg _)))


end Center

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
