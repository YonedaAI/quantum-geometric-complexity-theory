module

public import QGCT.Cycles.SatCloudLineRate

/-!
# Limit price for SAT and a universal obstruction for assisted bits

Thresholds are independent of the field and the two chosen distinct
values. For any fixed exponent, a sufficient fractional discount forces
a cloud exceeding the corresponding polynomial on that same slice.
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

open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

open Filter Topology

theorem eventually_threshold (a d q : ℕ) :
    ∀ᶠ n : ℕ in atTop, (q+1)*(8*low (a+n.size*d)+3) ≤ n := by
  have hp : PolynomiallyBounded (fun s : ℕ =>
      2*((q+1)*(8*((a+s*d)*(8*(a+s*d)+19)+8*(a+s*d)+655)+3))) := by fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  have he := Nat.le_of_mul_le_mul_left
    ((hu _ (Nat.lt_size.mpr hn).le).le.trans (length_power hn')) (by decide : 0 < 2)
  unfold low pinCost
  have ht := Nat.size_le_self (a+n.size*d)
  exact le_trans (by gcongr) he

theorem eventually_discount (q d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (η : Rate) (φ : Bool → K) (f : Word → Bool),
      η.Calibrated → Function.Injective φ →
      32*(q+1:ℝ)*price η (φ ∘ f) n < (q:ℝ)*n^2 →
      ∃ t > 36*(n+1)^(d*2), Nonempty (Cloud f n t) := by
  filter_upwards [eventually_threshold 6 (d*2) q] with n hn
  intro η φ f hη hφ hp
  obtain ⟨t,ht,hC⟩ := rate_cloud hη hφ hn hp
  have he := exceeds n d
  rw [show sufficientPins n d-1 = 6+n.size*(d*2) by unfold sufficientPins;omega] at he
  exact ⟨t,he.trans_le ht,hC⟩

theorem eventually_assisted (hη : η.Calibrated) (hφ : Function.Injective φ)
    (h : Assisted f d) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, (q:ℝ)*n^2 ≤ 32*(q+1:ℝ)*price η (φ ∘ f) n := by
  filter_upwards [eventually_discount (K := K) q d] with n hn
  by_contra! hp
  obtain ⟨_,ht,⟨C⟩⟩ := hn η φ f hη hφ hp
  exact ht.not_ge (C.bound h)

theorem density_lower {P : ℝ} {ε : ℝ} (hε : 0 < ε) (hq : 1 < (q:ℝ)*ε)
    (hn : 1 ≤ n) (hp : (q:ℝ)*n^2 ≤ 32*(q+1:ℝ)*P) :
    1/32-ε < P/(n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 32*(q+1:ℝ))
  nlinarith only [hp,mul_lt_mul_of_pos_right hq (sq_pos_of_pos hn'),
    mul_pos hε (sq_pos_of_pos hn'),sq_pos_of_pos hn']

theorem density_upper {P : ℝ} {ε : ℝ} (hq : 1 < (q:ℝ)*ε)
    (hn : 1 ≤ n) (hp : 32*(q:ℝ)*P ≤ (q+1:ℝ)*n^2) :
    P/(n:ℝ)^2 < 1/32+ε := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 32*(q:ℝ))
  nlinarith only [hp,mul_lt_mul_of_pos_right hq (sq_pos_of_pos hn'),sq_pos_of_pos hn']

theorem price_limit (hη : η.Calibrated) (hφ : Function.Injective φ) :
    Tendsto (fun n : ℕ => price η (φ ∘ answer) n / (n:ℝ)^2) atTop (𝓝 (1/32)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  have he := (div_lt_iff₀ hε).mp hq
  have hq' : 1 ≤ q := by
    by_contra! hh
    rw [show q = 0 by omega] at he
    norm_num at he
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((q+1)*(8*low 0+3)),
    eventually_ge_atTop (2*fees (8*q))] with n hn hl hu
  obtain ⟨h₁,h₂⟩ := rate_sharp hη hφ hq' hl hu
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [density_lower hε he hn h₁]
  linarith only [density_upper he hn h₂]


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
