module

public import QGCT.Cycles.SatCloudKraft

/-!
# Sharp first-order exponent of orthogonal SAT families

Both normalized bounds are stated with natural numbers. Each fixed
accuracy parameter works eventually at every length. The upper bound
holds simultaneously for all classical bits and all disjoint families.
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


open Filter

theorem length_upper (n : ℕ) :
    n ≤ (slots n - 1 + 2) * (8*n.size+19) + 190 := by
  have he : n-190 < (slots n + 1)*(8*n.size+19) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*n.size+19)).mp (Nat.lt_succ_self _)
  have ht := he.trans_le (Nat.mul_le_mul_right _
    (show slots n+1 ≤ slots n-1+2 by omega))
  omega

theorem length_power (hn : 1 ≤ n) : 2^n.size ≤ 2*n := by
  have hp : 0 < n.size := Nat.lt_size.mpr (by simpa)
  have hh : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  calc
    _ = 2^((n.size-1)+1) := by rw [show n.size-1+1=n.size by omega]
    _ ≤ _ := by rw [pow_succ'];exact Nat.mul_le_mul_left _ hh

theorem normalized_lower (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, c*n ≤ (c+1)*(8*n.size)*(slots n-1) := by
  filter_upwards [adequate (64*c) 0,eventually_ge_atTop (2^(64*c)),
    eventually_ge_atTop 380] with n hs hn hn'
  have ht := slots_ge hn'
  have hu := Nat.lt_size.mpr hn
  have hv : 64*c ≤ slots n-1 := by omega
  have h₁ := Nat.mul_le_mul_right (slots n-1) (show 64*c ≤ n.size by omega)
  have h₂ := Nat.mul_le_mul_left n.size hv
  have h₄ : 64*c ≤ n.size*(slots n-1) :=
    (show 64*c ≤ n.size by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hb := Nat.mul_le_mul_left c (length_upper n)
  nlinarith only [h₁,h₂,h₄,hb]

theorem normalized_upper (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ a, c*(8*n.size)*ceiling n a ≤ (c+1)*n := by
  let M := 2*(c+1)
  have hM : 0 < M := by omega
  have hp : PolynomiallyBounded (fun u : ℕ => 4*c*(8*(M*(u+1)))) := by fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^(M*u)),eventually_ge_atTop 1] with n hn hn'
  let d := n.size/M
  let a := n.size-d
  have hd : M*d ≤ n.size := Nat.mul_div_le ..
  have hd' : n.size < M*(d+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  have hs : u ≤ d :=
    (Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm];exact (Nat.lt_size.mpr hn).le)
  have hds : d ≤ n.size := Nat.div_le_self ..
  have hm : 4*c*(8*n.size) ≤ 2^d := (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hd'.le)).trans (hu _ hs).le
  have ha : 2^d * 2^a ≤ 2*n := by
    rw [← pow_add,show d+a=n.size by unfold a;omega]
    exact length_power hn'
  have h₁ : 2*(c*(8*n.size)*2^a) ≤ n := by
    have := (Nat.mul_le_mul_right (2^a) hm).trans ha
    nlinarith only [this]
  have h₂ : 2*(c*(8*n.size)) ≤ (2*c+1)*(8*(a+1)) := by
    have ha' : n.size = d+a := by unfold a;omega
    unfold M at hd
    nlinarith only [ha',hd,Nat.zero_le d,Nat.zero_le c]
  have h₃ : 2*(c*(8*n.size)) * (n / (8*(a+1))) ≤ (2*c+1)*n :=
    (Nat.mul_le_mul_right (n / (8*(a+1))) h₂).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_div_le n (8*(a+1))))
  refine ⟨a,?_⟩
  unfold ceiling
  nlinarith only [h₁,h₃]


theorem relative_ceiling (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ a, c * ceiling n a ≤ (c+1)*(slots n-1) := by
  let u := 2*c+1
  have hm : c*(u+1)^2 ≤ (c+1)*u^2 := by unfold u;nlinarith
  filter_upwards [normalized_lower u,normalized_upper u,
    eventually_ge_atTop 190] with n hl hh hn
  obtain ⟨a,ha⟩ := hh
  have hp : 0 < u * (8*n.size) := Nat.mul_pos (by omega)
    (Nat.mul_pos (by decide) (size_pos hn))
  refine ⟨a,Nat.le_of_mul_le_mul_left ?_ hp⟩
  calc
    _ = c * (u*(8*n.size)*ceiling n a) := by ring
    _ ≤ c * ((u+1)*n) := Nat.mul_le_mul_left _ ha
    _ ≤ u * (8*n.size) * ((c+1)*(slots n-1)) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < u by omega)
      calc
        _ = (c*(u+1)) * (u*n) := by ring
        _ ≤ (c*(u+1)) * ((u+1)*(8*n.size)*(slots n-1)) := Nat.mul_le_mul_left _ hl
        _ = (c*(u+1)^2) * ((8*n.size)*(slots n-1)) := by ring
        _ ≤ ((c+1)*u^2) * ((8*n.size)*(slots n-1)) := Nat.mul_le_mul_right _ hm
        _ = _ := by ring

theorem optimal_power (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Type) [Fintype I] (Y : I → Word),
      Separated Y n → (Fintype.card I)^c ≤ (2^(slots n-1))^(c+1) := by
  filter_upwards [relative_ceiling c] with n hn
  obtain ⟨a,ha⟩ := hn
  intro I _ Y h
  apply (Nat.pow_le_pow_left (h.ceiling a) c).trans
  rw [← pow_mul,← pow_mul,mul_comm (ceiling n a),mul_comm (slots n-1)]
  exact Nat.pow_le_pow_right (by decide) ha

theorem sharp_clouds (A : Type*) [Ring A] (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Word → Bool) (k : ℕ), Supported A n k f →
      k < directions n →
      Nonempty (Cloud f n (2^(slots n-1))) ∧
        ∀ (g : Word → Bool) (r : ℕ), Cloud g n r → r^c ≤ (2^(slots n-1))^(c+1) := by
  filter_upwards [optimal_power c,eventually_ge_atTop 190] with n hh hn
  intro f k hs hk
  refine ⟨hs.cloud hn hk,fun g r C => ?_⟩
  simpa only [Fintype.card_fin] using
    hh (Fin r) C.sample ⟨C.sample_length,C.light,C.orthogonal⟩

end CloudGeometry

end QGCT.Cycles
