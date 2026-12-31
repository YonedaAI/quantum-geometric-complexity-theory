module

public import QGCT.Masking.QuerySignalGauge
public import QGCT.Masking.EvenTransfer

/-!
# Repair to a shared linear quotient with equal even moments
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

/-- At each leaf, both tables have cheap repairs with equal quotient data. -/
def Bridge (q m k : ℕ) : ℕ → BooleanFunction n → BooleanFunction n → Prop
  | 0, f, g => ∃ (P : Chart n m) (u v : BooleanFunction n), P.Fixed u ∧ P.Fixed v ∧
      Noise.edits f u ≤ q ∧ Noise.edits g v ≤ q ∧ EvenAgreement (u ∘ P.lift) (v ∘ P.lift) k
  | r+1, f, g => ∀ a ∈ directions n, Bridge q m k r (diff f a) (diff g a)

theorem Bridge.symm (h : Bridge q m k r f g) : Bridge q m k r g f := by
  induction r generalizing f g with
  | zero =>
    obtain ⟨P,u,v,hu,hv,hf,hg,he⟩ := h
    exact ⟨P,v,u,hv,hu,hg,hf,he.symm⟩
  | succ r ih => exact fun a ha => ih (h a ha)

theorem edit_entry (h : Near f g 1 d δ) {u : BooleanFunction n}
    (hf : Noise.edits f u ≤ q) :
    Near u g 1 d (δ+2*d*q/2^n) := by
  apply near_iff.mpr
  intro xs
  have ht := (near_iff.mp h) xs
  rw [pow_one,pow_one,pow_one] at ht ⊢
  rw [add_mul,div_mul_cancel₀ _ (by positivity),add_comm]
  apply (abs_sub_le _ (moment f xs) _).trans
  apply add_le_add _ ht
  rw [abs_sub_comm]
  exact (Mixed.raw_edits f u xs).trans (by gcongr)

theorem within_grid (hδ : δ*2^m ≤ 1) (hx : 2*d*q*2^m < 2^n) :
    (δ+2*d*q/2^n)*2^m < 2 := by
  have hh : (2:ℝ)*d*q*2^m < 2^n := by exact_mod_cast hx
  rw [add_mul,div_mul_eq_mul_div]
  have he := (div_lt_one (by positivity : 0 < (2:ℝ)^n)).mpr hh
  linarith only [hδ,he]

theorem Evidence.bridge {l : ℕ} (h : Evidence W E₀ r l f g) (hg : Tree m l g)
    (hw : Near f g 1 (2^(l+1)*k) δ) (hk : 0 < k) (hδ : δ*2^m ≤ 1)
    (hx : 2*(2*k)*allowance W E₀ r n*2^m < 2^n) :
    Bridge (allowance W E₀ r n) m k l f g := by
  induction l generalizing f g with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    have hh : Near f g 1 (2*k) δ := hw
    have hδ' : δ ≤ 1 := by
      by_contra! hv
      exact hδ.not_gt (one_lt_mul_of_lt_of_le hv (one_le_pow₀ (by norm_num)))
    obtain ⟨u,hu,he⟩ := h.repair hP (hh.lower hk) hδ'
    have hf : Noise.edits f u ≤ allowance W E₀ r n := by omega
    refine ⟨P,u,g,hu,hP,hf,by simp [Noise.edits],?_⟩
    exact Near_grid ((edit_entry hh hf).descend hu hP) (within_grid hδ hx)
  | succ l ih =>
    intro a ha
    rw [pow_succ',mul_assoc,two_mul] at hw
    exact ih (h.diff a) (hg a ha) (hw.diff a)

theorem Evidence.aligned {l : ℕ} (h : Evidence W E₀ r l f g) (hg : Tree m l g)
    (hw : Approx f g (2^l*d) δ) (hd : m < d + Nat.clog 2 (d+1))
    (hd' : 2 ≤ d) (hδ : δ*2^m ≤ 1)
    (hx : 2*d*allowance W E₀ r n*2^m < 2^n) : Aligned (allowance W E₀ r n) l f g := by
  induction l generalizing f g with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    rw [pow_zero,one_mul] at hw
    have hδ' : δ ≤ 1 := by
      by_contra! hv
      exact hδ.not_gt (one_lt_mul_of_lt_of_le hv (one_le_pow₀ (by norm_num)))
    obtain ⟨u,hu,he⟩ := h.repair hP (hw 2 hd') hδ'
    have hf : Noise.edits f u ≤ allowance W E₀ r n := by omega
    exact ⟨u,(hw.edit hf).translated hu hP hd (within_grid hδ hx),hf⟩
  | succ l ih =>
    intro a ha
    rw [pow_succ',mul_assoc] at hw
    exact ih (h.diff a) (hg a ha) (hw.diff a)

end Coherent.Quotients.Fusion

end QGCT.Masking
