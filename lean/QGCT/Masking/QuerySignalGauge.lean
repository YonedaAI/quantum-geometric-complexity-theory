module

public import QGCT.Masking.QuerySignalBudgeted

/-!
# Joint precision by degree and power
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

abbrev Gauge := ℕ → ℕ → ℕ → ℝ

variable {E₀ E₁ : Gauge}

/-- Entry tolerance by width, degree and number of copies. -/
def ReadsAt (W : Schedule) (E : Gauge) : Magnitude.Tests :=
  fun n f g => ∀ d, ∀ c ∈ W n d, Near f g c d (E n d c)

def NonnegOn (W : Schedule) (E : Gauge) :=
  ∀ᶠ n in atTop, ∀ d, ∀ c ∈ W n d, 0 ≤ E n d c

def Permitted (W : Schedule) (E : Gauge) (r n q : ℕ) :=
  ∀ t ≥ 2^r, ∀ c, c+1 ∈ W n (2*t) → 1 - E n (2*t) (c+1) ≤ (1 - (q:ℝ)/2^n)^(c+1)

/-- Raw discrepancy budget forced at depth r by adequately long even measurements. -/
def allowance (W : Schedule) (E : Gauge) (r n : ℕ) :=
  Nat.findGreatest (Permitted W E r n) (2^n)

def Evidence (W : Schedule) (E : Gauge) (r d : ℕ) (f g : BooleanFunction n) :=
  ∀ t ≥ 2^r, ∀ c, c+1 ∈ W n (2*t) → Near f g (c+1) (2^(d+1)) (E n (2*t) (c+1))

theorem allowance_le : allowance W E₀ r n ≤ 2^n := Nat.findGreatest_le _

theorem permitted_allowance (he : ∀ d, ∀ c ∈ W n d, 0 ≤ E₀ n d c) :
    Permitted W E₀ r n (allowance W E₀ r n) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  intro t _ c hc
  simpa only [Nat.cast_zero,zero_div,sub_zero,one_pow,sub_le_self_iff] using he _ _ hc

theorem Permitted.le (h : Permitted W E₀ r n q) (hq : q ≤ 2^n) :
    q ≤ allowance W E₀ r n := Nat.le_findGreatest hq h

theorem Permitted.mono (h : Permitted W E₀ r n q) (hq : q ≤ 2^n) (hj : j ≤ q) :
    Permitted W E₀ r n j := by
  intro t ht c hc
  apply (h t ht c hc).trans
  apply pow_le_pow_left₀
  · rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hq
  gcongr

theorem ReadsAt.evidence (h : ReadsAt W E₀ n f g) (r : ℕ) : Evidence W E₀ r r f g := by
  intro t ht c hc
  rw [pow_succ']
  exact (h _ _ hc).lower ht

theorem Evidence.diff (h : Evidence W E₀ r (d+1) f g) (x : BitString n) :
    Evidence W E₀ r d (Noise.diff f x) (Noise.diff g x) := by
  intro t ht c hc
  have hh := h t ht c hc
  rw [pow_succ',two_mul] at hh
  exact hh.diff _

theorem kernel_weight (v : BitString n) :
    normalized f ![origin n,v] = 1 - ((2*weight (Noise.diff f v) : ℕ):ℝ)/2^n := by
  have he := signed_pair_value f v false
  have hh : failures f v false = weight (Noise.diff f v) := by
    rw [diff,Noise.weight_combine]
    unfold failures Noise.edits
    congr 1
    ext x
    rw [mem_filter,mem_filter]
    simp [translates,ne_comm]
  rw [hh,sign] at he
  simp only [Bool.false_eq_true,ite_false,mul_one] at he
  rw [normalized,he,sub_div,div_self (by positivity)]
  push_cast
  rfl

theorem Evidence.repair (h : Evidence W E₀ r 0 f g) (hg : P.Fixed g)
    (hu : Near f g 1 2 δ) (hδ : δ ≤ 1) :
    ∃ u, P.Fixed u ∧ 2*Noise.edits f u ≤ allowance W E₀ r n := by
  obtain ⟨u,hP,he⟩ : ∃ u, P.Fixed u ∧ Noise.edits f u ≤ allowance W E₀ r n / 2 := by
    apply patch_kernel
    intro v hv
    rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
    have hh := hu ![origin n,v]
    rw [pow_one,pow_one,kernel_pair_value hg v hv,kernel_weight] at hh
    have ht : (((2*weight (Noise.diff f v):ℕ):ℝ)/2^n) ≤ 1 := by
      linarith only [(abs_le.mp hh).1,hδ]
    apply Permitted.le _ (by
      rw [div_le_iff₀ (by positivity),one_mul] at ht
      exact_mod_cast ht)
    intro t ht c hc
    have hx := h t ht c hc ![origin n,v]
    rw [kernel_pair_value hg v hv,one_pow,kernel_weight] at hx
    linarith only [(abs_le.mp hx).1]
  exact ⟨u,hP,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by decide)).mp he⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
