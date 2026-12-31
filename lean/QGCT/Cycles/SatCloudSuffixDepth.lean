module

public import QGCT.Cycles.SatCloudSuffixPacking

/-!
# A common SAT suffix table inside every successful label

Take r=7+2d·size(n). At all sufficiently large n one prefix pattern
works at once for every raw SAT instance of length at most
floor((n−19r−224)/(r+9)), with a fixed length-dependent extension.
In fact at most 36(n+1)^(2d) of the 2^r patterns fail anywhere.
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

open Filter

def depth (n r : ℕ) := (n-19*r-224)/(r+9)

theorem depth_le (n r : ℕ) : depth n r + margin (depth n r/8) r ≤ n ∨
    n < 19*r+224 := by
  by_cases hn : 19*r+224 ≤ n
  · left
    let m := depth n r
    have hd : m*(r+9) ≤ n-19*r-224 := Nat.div_mul_le_self ..
    have he : 8*(m/8) ≤ m := Nat.mul_div_le ..
    unfold margin
    change m + (r*(8*(m/8)+19)+64*(m/8)+224) ≤ n
    nlinarith only [hd,he,hn,Nat.mul_le_mul_left r he,show n-19*r-224+19*r+224=n by omega]
  exact Or.inr (lt_of_not_ge hn)

theorem depth_compare (n r : ℕ) :
    n < (depth n r+1)*(r+9) + 19*r+224 := by
  have h : n-19*r-224 < (depth n r+1)*(r+9) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < r+9)).mp (Nat.lt_succ_self _)
  omega

def Prepared (n r : ℕ) := 1 ≤ r ∧ 8*r*(r+9)+19*r+224 ≤ n

theorem Prepared.available (h : Prepared n r) :
    2 ≤ depth n r ∧ r ≤ 2^(depth n r/8) ∧ depth n r + margin (depth n r/8) r ≤ n := by
  obtain ⟨hr,hh⟩ := h
  have he : 8*r ≤ depth n r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < r+9)).mpr (by omega)
  refine ⟨by omega,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right
    (by decide) (by omega)),(depth_le n r).resolve_right (by omega)⟩

theorem prepared (a e : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ n : ℕ in atTop, Prepared n (a+n.size*e) := by
  have hp : PolynomiallyBounded (fun s : ℕ =>
      (8*(a+s*e)*(a+s*e+9)+19*(a+s*e)+224)*2) := by fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  have hh := (hu _ (Nat.lt_size.mpr hn).le).trans_le (length_power hn')
  exact ⟨by omega,by omega⟩

theorem many_restrictions (ha : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, let r := sufficientPins n d
                        let m := depth n r
                        ∃ c : Bool, Unified f n c ∧
                          (badPrefixes f (m/8) r n m c).card ≤ 36*(n+1)^(d*2) := by
  filter_upwards [prepared 7 (d*2) (by decide)] with n hn
  let r := sufficientPins n d
  have hh : 2*(36*(n+1)^(d*2)) < 2^r := by
    have h := Nat.mul_lt_mul_of_pos_left (exceeds n d) (by decide : 0 < 2)
    rw [← pow_succ',show sufficientPins n d-1+1 = r by unfold r sufficientPins;omega] at h
    exact h
  obtain ⟨hm,hr,ht⟩ := (show Prepared n r from hn).available
  exact saturation ha hm le_rfl hr ht hh

theorem necessary (ha : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, Contains f n (depth n (sufficientPins n d)) := by
  filter_upwards [prepared 7 (d*2) (by decide)] with n hn
  let r := sufficientPins n d
  have hh : 2*(36*(n+1)^(d*2)) < 2^r := by
    have h := Nat.mul_lt_mul_of_pos_left (exceeds n d) (by decide : 0 < 2)
    rw [← pow_succ',show sufficientPins n d-1+1 = r by unfold r sufficientPins;omega] at h
    exact h
  obtain ⟨hm,hr,ht⟩ := (show Prepared n r from hn).available
  by_contra he
  obtain ⟨_,hz,⟨C⟩⟩ := obstruction hm le_rfl hr ht hh he
  exact hz.not_ge (C.bound ha)

theorem forced_clouds
    (h : ∀ e : ℕ, ∃ᶠ n : ℕ in atTop, ¬ Contains f n (depth n (sufficientPins n e)))
    (a d N : ℕ) : ∃ n ≥ N, ∃ z > a*(n+1)^d, Nonempty (Cloud f n z) := by
  let e := a+d+1
  obtain ⟨n,he,hn,hp,hn'⟩ := ((h e).and_eventually ((eventually_ge_atTop N).and
    ((prepared 7 (e*2) (by decide)).and (eventually_ge_atTop 1)))).exists
  let r := sufficientPins n e
  obtain ⟨hm,hr,ht⟩ := (show Prepared n r from hp).available
  have hs : 1 ≤ n.size := Nat.lt_size.mpr (by simpa)
  have hh : 2*(a*(n+1)^d) < 2^r := by
    have hu := Nat.mul_lt_mul_of_pos_left (raw_power a d n) (by decide : 0 < 2)
    rw [← pow_succ'] at hu
    exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by unfold r sufficientPins e;nlinarith))
  exact ⟨n,hn,obstruction hm le_rfl hr ht hh he⟩


end Suffix

end CloudGeometry

end QGCT.Cycles
