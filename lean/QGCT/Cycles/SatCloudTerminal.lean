module

public import QGCT.Cycles.SatCloudOddOrder

/-!
# Near-full algebraic order on every sufficiently long assisted slice

No locality, symmetry or computational cost restriction is imposed on
the label. The finite bound follows from the cloud cap alone.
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

def overhead (r : ℕ) := margin r.size r

theorem available_odd {M : ℕ} (h : Cap f n M) (hr : 1 ≤ r)
    (hn : overhead r+1 ≤ n) (hs : M < 2^r) : OddEnd f n (n-overhead r) :=
  cap_odd h (Nat.size_pos.mpr hr) (Nat.size_le.mp le_rfl) hn hs

theorem low_cloud {A : Type*} [AddCommGroup A] {φ : Bool → A} (hf : OddFaithful φ)
    (h : Low n k (φ ∘ f)) (hr : 1 ≤ r) (hn : k + overhead r < n) :
    ∃ t ≥ 2^r, Nonempty (Cloud f n t) := by
  obtain ⟨t,ht,hC⟩ := even_cloud (Nat.size_pos.mpr hr)
    (Nat.size_le.mp le_rfl : r < 2^r.size)
    (by change overhead r+1 ≤ n;omega) (Nat.sub_lt (by positivity) (by decide : 0 < 1))
    (f := f) (fun he => by
      have hh : n-overhead r ≤ k := he.order hf h
      omega)
  exact ⟨t,by omega,hC⟩

theorem cap_order {A : Type*} [AddCommGroup A] {φ : Bool → A} (hf : OddFaithful φ)
    (hl : Low n k (φ ∘ f)) {M : ℕ} (h : Cap f n M) (hr : 1 ≤ r) (hs : M < 2^r) :
    n ≤ k + overhead r := by
  by_contra! hn
  obtain ⟨t,ht,⟨C⟩⟩ := low_cloud hf hl hr hn
  exact hs.not_ge (ht.trans (h _ C))

theorem assisted_order {A : Type*} [AddCommGroup A] {φ : Bool → A} (hf : OddFaithful φ)
    (h : Assisted f d) (hl : Low n k (φ ∘ f)) :
    n ≤ k + overhead (sufficientPins n d - 1) :=
  cap_order hf hl (fun _ C => C.bound h)
    (by unfold sufficientPins;omega) (exceeds n d)

theorem assisted_bool (h : Assisted f d) (hl : Low n k f) :
    n ≤ k + overhead (sufficientPins n d - 1) := assisted_order odd_bool h hl

theorem assisted_zero {K : Type*} [Ring K] [CharZero K] [NoZeroDivisors K]
    {φ : Bool → K} (hf : Function.Injective φ)
    (h : Assisted f d) (hl : Low n k (φ ∘ f)) :
    n ≤ k + overhead (sufficientPins n d - 1) :=
  assisted_order (odd_charZero hf) h hl

open Filter

theorem eventually_available (a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, overhead (a+n.size*d) + 1 ≤ n := by
  have hp : PolynomiallyBounded (fun s : ℕ =>
      2*((a+s*d+2)*(8*(a+s*d)+27)+30+33+1)) := by fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  have he := Nat.le_of_mul_le_mul_left
    ((hu _ (Nat.lt_size.mpr hn).le).le.trans (length_power hn')) (by decide : 0 < 2)
  unfold overhead margin extent
  have hk := Nat.mul_le_mul_left 8 (Nat.size_le_self (a+n.size*d))
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 27)) 30) 33) 1) he

theorem assisted_odd (h : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, OddEnd f n (n-overhead (sufficientPins n d-1)) := by
  filter_upwards [eventually_available 6 (d*2)] with n hn
  have he : sufficientPins n d-1 = 6+n.size*(d*2) := by unfold sufficientPins;omega
  exact available_odd (fun _ C => C.bound h) (by omega) (by rwa [he]) (exceeds n d)

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
