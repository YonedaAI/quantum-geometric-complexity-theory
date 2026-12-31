module

public import QGCT.Masking.QuerySignalFull

/-!
# A single fixed-order certificate for any fixed structural depth

At depth r, one accurate measurement of all tuples of order 2^(r+1)
suffices to certify every required quotient. Its positive power can be
arbitrarily large and can vary with the width.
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


theorem Shared.increase (h : Shared m r f g) : Shared m (r+1) f g := by
  induction r generalizing f g with
  | zero =>
    obtain ⟨P,hf,hg⟩ := h
    exact fun z _ => ⟨P,hf.diff z,hg.diff z⟩
  | succ _ ih => exact fun z hz => ih (h z hz)

theorem Shared.raise (h : Shared m r f g) (hr : r ≤ d) : Shared m d f g := by
  induction d,hr using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.increase

namespace Fusion

open Mixed (Schedule pair)
open Magnitude (Resource)

variable {α a b : ℝ} {M N C : Magnitude.Tests} {U V : ℕ → Set ℕ}
    {W : Schedule} {A D Q : ℕ → ℕ} {R : Resource}

def Witness (r : ℕ) (M : Magnitude.Tests) :=
  ∀ᶠ n in atTop, ∀ f g, M n f g → ∃ c t ε, 2^r ≤ t ∧ Allows n ε ∧ Near f g (c+1) (2*t) ε

def certified (α : ℝ) : Magnitude.Tests :=
  fun n f g => ∀ j, Tree (width α n) j g → Shared (width α n) (j+1) f g

theorem certified_self (α : ℝ) : Certifies α (certified α) :=
  fun j => Eventually.of_forall fun _ _ _ hg hh => hh j hg

theorem Witness.certified (h : Witness r M) (α : ℝ) :
    ∀ᶠ n in atTop, ∀ f g, Tree (width α n) r g → M n f g → Fusion.certified α n f g := by
  filter_upwards [h] with n hn
  intro f g hg hm j hj
  obtain ⟨c,t,ε,ht,he,hh⟩ := hn f g hm
  rcases le_total j r with hr|hr
  · exact hh.shared ((Nat.pow_le_pow_right (by decide : 0<2) hr).trans ht) he hj
  exact (hh.shared ht he hg).raise (Nat.succ_le_succ hr)

theorem Witness.weaken (h : Witness r M) (he : ∀ n f g, N n f g → M n f g) :
    Witness r N :=
  h.mono fun n hn f g hh => hn f g (he n f g hh)

theorem witness (hs : Mixed.Sees W b C) (hb : 2 ≤ b)
    (hw : ∀ᶠ n in atTop, ∃ t ≥ 2^r, ∃ c, c+1 ∈ W n (2*t)) : Witness r C := by
  filter_upwards [hs,allowed hb,hw] with n hn hh ht
  intro f g hm
  obtain ⟨t,ht,c,hc⟩ := ht
  refine ⟨c,t,error b n,ht,hh,?_⟩
  rw [near_iff]
  have hv : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
    rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
  rw [hv]
  exact hn f g hm _ _ hc

theorem Conditional.certified (h : Conditional α U M) :
    Profile α U (pair (Fusion.certified α) M) := by
  refine ⟨h.transfer _ (certified_self α),?_⟩
  obtain ⟨a,ha,D,hD,hd⟩ := h.lower
  refine ⟨a,ha,D,hD,?_⟩
  filter_upwards [hd] with n hn
  intro P f g hs hh
  refine ⟨?_,hn _ _ _ hs hh⟩
  intro j _
  have hu : Shared (width α n) 0 (f ∘ P.drop) (g ∘ P.drop) :=
    ⟨P,fun _ _ he => congrArg f he,fun _ _ he => congrArg g he⟩
  exact hu.raise (Nat.zero_le _)

end Fusion
end Coherent.Quotients

end QGCT.Masking
