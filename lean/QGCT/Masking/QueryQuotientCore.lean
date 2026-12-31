module

public import QGCT.Masking.QueryQuotientGrowth

/-!
# The powered comparison on variable-width quotient spaces

The sequence index may differ from the width. This allows arbitrary
width changes subject to the linear upper bound, including repetitions
and nonmonotone choices.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

def Transfers (R : Resource) (M : ℕ → ℕ) (c : ℕ) (e : ℕ → ℝ) :=
  ∀ T, Scale T → ∀ F G : Family M,
    (∀ᶠ j in atTop, Near (F j) (G j) c (2*T j) (e j)) → Small R G → Small R F

def LinearWidth (M : ℕ → ℕ) := ∃ A : ℕ, 0 < A ∧ ∀ᶠ j in atTop, M j ≤ j*A

theorem LinearWidth.poly (h : LinearWidth M) : PolynomiallyBounded M := by
  obtain ⟨A,_,ha⟩ := h
  exact (show PolynomiallyBounded (fun j => j*A) by fun_prop).mono ha

theorem LinearWidth.resolves (h : LinearWidth M) (ht : Scale T) :
    ∃ B, PolynomiallyBounded B ∧ ∀ᶠ j in atTop, 0 < B j ∧ Resolves (M j) (B j) (T j) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨d,hd⟩ := ht.resolves_even
  refine ⟨fun j => (j^d)^A,by fun_prop,?_⟩
  filter_upwards [ha,hd,eventually_ge_atTop 1] with j hj hr hp
  refine ⟨by positivity,?_⟩
  unfold Resolves
  rw [← pow_mul,mul_comm A,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left hr _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)

def bill (n l B s : ℕ) :=
  Cycles.paid n (l+1+(l+1)) (B^(l+1+(l+1)+8)) s

theorem bill_poly {B S : ℕ → ℕ} (hm : PolynomiallyBounded M) (hb : PolynomiallyBounded B)
    (hs : PolynomiallyBounded S) (l : ℕ) :
    PolynomiallyBounded (fun j => bill (M j) l (B j) (S j)) := by
  unfold bill Cycles.paid reconstruction Game.samples
  fun_prop

theorem Near.protected (h : Near f g (c+1) (2*t) ε) (ht : r*k ≤ t) (hr : r ≤ 2^n)
    (he : 0 ≤ ε) (hw : 64*(ε^2*((2:ℝ)^n)^(c+2)) < r) :
    Sparsify.Protected f g c k := by
  apply Sparsify.protected_of_close (near_iff.mp h) ht hr (by positivity)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_right hw (by positivity : 0 < ((2:ℝ)^n)^c))
  ring

def Precision (M : ℕ → ℕ) (c : ℕ) (e : ℕ → ℝ) :=
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ j in atTop, r ≤ 2^(M j) ∧ 0 ≤ e j ∧
    64*((e j)^2*((2:ℝ)^(M j))^(c+1)) < r

theorem core (hm : LinearWidth M) (he : Precision M (c+1) e) :
    Transfers size M (c+1) e ∧ Transfers batchSize M (c+1) e := by
  obtain ⟨r,hr,he⟩ := he
  have hc (T : ℕ → ℕ) (hT : Scale T) (F G : Family M)
      (h : ∀ᶠ j in atTop, Near (F j) (G j) (c+1) (2*T j) (e j)) :
      ∃ B, PolynomiallyBounded B ∧ ∀ᶠ j in atTop,
        size (F j) ≤ bill (M j) c (B j) (size (G j)) ∧
        batchSize (F j) ≤ bill (M j) c (B j) (batchSize (G j)) := by
    obtain ⟨B,hB,hb⟩ := hm.resolves (Sparsify.divide hT hr)
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,h,he] with j hj hh hu
    exact (hh.protected (Nat.mul_div_le ..) hu.1 hu.2.1 hu.2.2).bounds hj.1 hj.2
  constructor
  · intro T hT F G h hg
    obtain ⟨B,hB,hb⟩ := hc T hT F G h
    exact (bill_poly hm.poly hB hg c).mono (hb.mono fun _ hh => hh.1)
  intro T hT F G h hg
  obtain ⟨B,hB,hb⟩ := hc T hT F G h
  exact (bill_poly hm.poly hB hg c).mono (hb.mono fun _ hh => hh.2)

end Coherent.Quotients

end QGCT.Masking
