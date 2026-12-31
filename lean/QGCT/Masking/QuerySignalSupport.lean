module

public import QGCT.Masking.QuerySignalMoment

/-!
# Coarse support-limited observations on a certified quotient

At m quotient bits the residual precision floor is 2⁻ᵐ. The positive
bound uses only the initial support available in the original space.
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

theorem after_support (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (hb : (2:ℝ)^α ≤ b) (he : rate α (c+1) ≤ a*b^2) (hc : Certifies α C) :
    Transfer α (Joint.orders (Mixed.doubled W) (c+1)) (pair C (Joint.sparse W Q b)) := by
  obtain ⟨C,hC⟩ := local_estimate ha hq hb he
  obtain ⟨p,hp⟩ := exists_nat_gt (16*16384^2*|C| + 1)
  have hp' : 16*16384^2*C < (p:ℝ) := by linarith only [hp,le_abs_self C]
  have hu : 0 < p := by
    exact_mod_cast (show (0:ℝ) < p by linarith only [hp,abs_nonneg C])
  apply derive (fun n => supportedTest (c+1) (Q n) (1/b^n)) (c := c) hl
    (fun _ => supported_rule ..) (show 0 < 2*p by positivity)
  · intro r
    filter_upwards [hc r] with n hn
    rintro t ht ⟨l,hl',hw⟩ f g hg h
    have hv := h.2 l _ hw
    have hu := observed hv
    exact ⟨l,by omega,⟨hu,observed hv.symm⟩,hn f g hg h.1⟩
  filter_upwards [hC,(wide ha).growth (show PolynomiallyBounded (fun _ => p) by fun_prop)
    (by norm_num : (1:ℝ)<2)] with n hn hh
  intro u hu k hk f g t h ht
  exact (h.1.uniform hn.1 (by exact_mod_cast hh) ht hn.2 hp').bounds (by omega) hk

theorem after_supported (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : (2:ℝ)^α ≤ b) (hc : Certifies α C) :
    Transfer α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b)))
      (pair C (Joint.sparse W Q b)) := by
  have hp : 0 < b := (by positivity : 0 < (2:ℝ)^α).trans_le hb
  apply Transfer.power
  intro c he hu
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [admitted_iff ha (by positivity),mul_pow,Real.sq_sqrt (by positivity)] at hu
  exact after_support ha hl hq hb hu hc

theorem Conditional.supported (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : (2:ℝ)^α ≤ b) (hw : Mixed.PrefixSmall W (adjust α (Real.sqrt a*b))) :
    Conditional α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b)))
      (Joint.sparse W Q b) :=
  ⟨fun _ hc => after_supported ha hl hq ha' hb hc,
    sparse_lower_one ha hl hq ha' ((Real.one_le_rpow (by norm_num) ha.le).trans hb) hw⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
