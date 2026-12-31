module

public import QGCT.Cycles.SatCloudBinary

/-!
# Cost and error window of compact parity panels

The free dimension is asymptotic to n divided by 32 times the binary
length. For any fixed e, an error allowance of n^e still leaves the
sign-order boundary within an additive 2e+2 of the whole dimension.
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


namespace PolynomialPanel

namespace Compact

open Filter

def unitBudget (s : ℕ) := 32*s+138
def halfWidth (n : ℕ) := (n-190)/(2*unitBudget n.size)-1

theorem bill_le (hu : d ≤ n) (hn : 1 ≤ n) :
    bill d ≤ (d+1)*unitBudget n.size := by
  have hr : raw d ≤ n.size+3 := by
    unfold raw QGCT.Catalog.Split.Parity.width
    apply Nat.succ_le_succ
    rw [Nat.size_le,pow_add]
    have he : n < 2^n.size := Nat.size_le.mp le_rfl
    omega
  unfold bill
  rw [add_mul,one_mul,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold scale unitBudget;omega))
    (by unfold unitSize unitBudget;omega)

theorem fits (hn : 1 ≤ halfWidth n) :
    ∃ p q, bill (2*halfWidth n) + gapLength p q = n := by
  have hf : (halfWidth n+1)*(2*unitBudget n.size) ≤ n-190 := by
    have he : halfWidth n+1 = (n-190)/(2*unitBudget n.size) := by
      unfold halfWidth at hn ⊢
      omega
    rw [he]
    exact Nat.div_mul_le_self ..
  have hg : (2*halfWidth n+1)*unitBudget n.size ≤ n-190 := by
    rw [← mul_assoc] at hf
    exact (Nat.mul_le_mul_right _ (show 2*halfWidth n+1 ≤
      (halfWidth n+1)*2 by omega)).trans hf
  have hr : 2*halfWidth n+1 ≤ n-190 :=
    (Nat.le_mul_of_pos_right _ (by unfold unitBudget;omega)).trans hg
  have hb := (bill_le (by omega : 2*halfWidth n ≤ n) (by omega)).trans hg
  obtain ⟨p,q,he⟩ := fill (a := n - bill (2*halfWidth n)) (by omega)
  exact ⟨p,q,by omega⟩

theorem panel_cover (hn : 1 ≤ halfWidth n) :
    ∃ p q, ∀ u : BitString (2*halfWidth n), (matrixWord p q u).length = n := by
  obtain ⟨p,q,h⟩ := fits hn
  exact ⟨p,q,fun u => (matrix_length u).trans h⟩

theorem width_upper (hn : 1 ≤ halfWidth n) :
    n+1 ≤ halfWidth n * (8*unitBudget n.size) := by
  have he : n-190 < (halfWidth n+2)*(2*unitBudget n.size) := by
    rw [← Nat.div_lt_iff_lt_mul (by unfold unitBudget;omega)]
    unfold halfWidth
    omega
  have hu : 138 ≤ unitBudget n.size := by unfold unitBudget;omega
  nlinarith only [he,hu,hn,show n ≤ n-190+190 by omega,Nat.mul_le_mul_right (unitBudget n.size) hn]

theorem eventually_big (a e : ℕ) :
    ∀ᶠ n : ℕ in atTop, a*(8*unitBudget n.size)^e < halfWidth n := by
  have hp : PolynomiallyBounded (fun s : ℕ =>
      ((a*(8*unitBudget s)^e+2)*(2*unitBudget s)+190)*2) := by unfold unitBudget;fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  have h := (hu n.size (Nat.lt_size.mpr hn).le).trans_le (length_power hn')
  let v := a*(8*unitBudget n.size)^e
  have he : v+2 ≤ (n-190)/(2*unitBudget n.size) :=
    (Nat.le_div_iff_mul_le (by unfold unitBudget;omega)).mpr (by unfold v;omega)
  change v < _
  unfold halfWidth
  omega

theorem plenty (a e : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ halfWidth n ∧
      4*(a*(n+1)^e)*(e+1).factorial < (2*halfWidth n+1-(e+1))^(e+1) := by
  filter_upwards [eventually_big (4*a*(e+1).factorial) e,eventually_big e 0] with n hh he
  rw [pow_zero,mul_one] at he
  have hn : 1 ≤ halfWidth n := by omega
  refine ⟨hn,?_⟩
  calc
    _ ≤ 4*(a*(halfWidth n * (8*unitBudget n.size))^e)*(e+1).factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (width_upper hn) e)))
    _ = halfWidth n^e * (4*a*(e+1).factorial*(8*unitBudget n.size)^e) := by
      rw [mul_pow]
      ring
    _ < halfWidth n^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_left hh (by positivity)
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _


end Compact

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
