module

public import QGCT.Masking.QuerySignalRangeEdits

/-!
# Compatible families at every precision and power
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

theorem balance_sparse (hf : Noise.edits f (emptyTable n) ≤ k)
    (hg : Noise.edits g (emptyTable n) ≤ k) (hk : k ≤ 2^j) (hm : m+2+j ≤ n+1) :
    Sparse m (balance f) (balance g) := by
  have hh (u : BooleanFunction n) : weight u = Noise.edits u (emptyTable n) := by
    rw [← Noise.weight_combine]
    congr 1
    funext x
    simp [combine,emptyTable]
  have hu := Noise.weight_add f g
  rw [Noise.weight_combine,hh,hh] at hu
  unfold Sparse
  rw [balance_edits]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) hm)
  rw [pow_add,pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  omega

def massBudget (W : Schedule) (E : Gauge) (D : ℕ → ℕ) (γ : ℝ) (n : ℕ) :=
  min (allowance W E 0 n / (4*(D n+1))) (2^width γ n)

theorem EditTolerance.massAt (h : EditTolerance b M) (hα : 0 < α) (hl : α ≤ 1)
    (hb : 0 < b) (hb' : b < 2) (hw : EvenCap W) (he : NonnegOn W E₀) (r : ℕ) :
    ∃ D γ, PolynomiallyBounded D ∧ 0 < γ ∧
      MassAt α r (Mixed.pair (ReadsAt W E₀) M) (massBudget W E₀ D γ) := by
  obtain ⟨D,hD,hd⟩ := hw
  obtain ⟨β,hβ,hβ',hv⟩ := between_rates (b:=b) (by norm_num : (0:ℝ)<1) (by simpa using hb')
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (sub_pos.mpr hβ')
  have hh : ∀ᶠ n in atTop, width β n + 2 + width γ n ≤ n := by
    filter_upwards [linear_margin (by linarith only [hγ'] : (0:ℝ)<1-β-γ) 2] with n hn
    have h' : (width β n:ℝ)+2+width γ n ≤ n := by
      linarith only [hn,width_upper hβ n,width_upper hγ n]
    exact_mod_cast h'
  refine ⟨D,γ,hD,hγ,fun _ => 5,by fun_prop,?_⟩
  filter_upwards [hh,h.sparse hb hβ hv,hd,he,width_lower hα 1] with n hn hs hp he' ht
  cases n with
  | zero => omega
  | succ n =>
    let k := massBudget W E₀ D γ (n+1)
    have hk : k ≤ 2^width γ (n+1) := min_le_right ..
    have hq : 4*D (n+1)*k ≤ allowance W E₀ 0 (n+1) := by
      have hu : k ≤ allowance W E₀ 0 (n+1)/(4*(D (n+1)+1)) := min_le_left ..
      have hx := (Nat.le_div_iff_mul_le (by positivity)).mp hu
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (by omega)).trans hx
    let S := {f : BooleanFunction n | Noise.edits f (emptyTable n) ≤ k}
    refine ⟨balance '' S,balance (emptyTable n),Set.mem_image_of_mem _ (by simp [S,Noise.edits]),
      (Magnitude.balanced_size _).trans (Nat.add_le_add_right (zero_size n) 4),
      leading_tree ht (within hl _) r,?_,?_⟩
    · rw [Set.ncard_image_of_injective _ (Noise.balance_injective n)]
      exact Noise.edits_card _ (hk.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    exact ⟨balanced_reads hf hg hp he' hq,hs _ _ (balance_sparse hf hg hk hn)⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
