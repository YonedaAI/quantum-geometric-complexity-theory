module

public import QGCT.Quantum.ShieldDominator

/-!
# A uniform leading coefficient after any large local restriction

The coefficient is relative to the number of still free arcs. The
bound is uniform over every location of the restriction and every
assignment on it, for any fixed fractional margin below m / 2.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter QGCT.BooleanSemantics
open QGCT.Quantum.Scope

namespace QGCT.Quantum.Shield

variable {m k : ℕ} {E T : Finset (Fin (m*m))} {f : BooleanFunction (m*m)}

def threshold (k : ℕ) := 2*(27*k+k*loss k 1)

theorem half_free (hm : 2*(vertices T).card+30 ≤ m) : m*m ≤ 2*(free T).card := by
  have h₁ := free_card T
  have h₂ := Nat.mul_le_mul (show 2*(vertices T).card ≤ m by omega)
    (show 2*(vertices T).card ≤ m by omega)
  have h₃ : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₄ := Nat.mul_le_mul_left m (show 30 ≤ m by omega)
  linarith only [h₁,h₂,h₃,h₄]

theorem Panels.rate {C : Circuit signature (m*m) 1}
    (hk : 0 < k) (hm : threshold k ≤ m) (hm' : 12*cost k+30 ≤ m)
    (hf : Panels f E (cost k)) (hE : m*m ≤ 2*E.card)
    (hc : C.Computes interpretation (single f)) :
    3*k*E.card ≤ (k+257)*C.size+196*E.card := by
  have hw := Nat.mul_le_mul_left m (show 30 ≤ m by omega)
  have h := hf.gates hk (by omega) hc
  have hh := Nat.mul_le_mul_left (2*(27*k+k*(8*cost k+3^(k*k)))) (show 1 ≤ m by omega)
  have hb := Nat.mul_le_mul_right m hm
  unfold threshold loss at hb
  unfold loss at h
  linarith only [hh,hb,hE,h]

lemma parameter (r : ℝ) (hr : r < 3) :
    ∃ k : ℕ, 0 < k ∧ ((k:ℝ)+257)*r + 196 ≤ 3*k := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((196+257*r)/(3-r))
  have h : (196+257*r)/(3-r) < ((l+1:ℕ):ℝ) :=
    hl.trans_le (by exact_mod_cast Nat.le_succ l)
  exact ⟨l+1,Nat.succ_pos _,by linarith only [(div_lt_iff₀ (sub_pos.mpr hr)).mp h]⟩

theorem Panels.coefficient {C : Circuit signature (m*m) 1} {r : ℝ}
    (hk : 0 < k) (hb : ((k:ℝ)+257)*r+196 ≤ 3*k)
    (hm : threshold k ≤ m) (hm' : 12*cost k+30 ≤ m)
    (hf : Panels f E (cost k)) (hE : m*m ≤ 2*E.card)
    (hc : C.Computes interpretation (single f)) : r * E.card ≤ (C.size:ℝ) := by
  have h : 3*(k:ℝ)*E.card ≤ ((k:ℝ)+257)*(C.size:ℝ)+196*(E.card:ℝ) := by
    exact_mod_cast hf.rate hk hm hm' hE hc
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+257 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) E.card)]

theorem uniform (r δ : ℝ) (hr : r < 3) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (T : Finset (Fin (m*m))) (z : BitString (m*m)),
      ((vertices T).card : ℝ) ≤ (1/2-δ)*m →
      ∀ C : Circuit signature (m*m) 1, C.Computes interpretation (single (problem T z)) →
        r*(free T).card ≤ (C.size:ℝ) := by
  obtain ⟨k,hk,hb⟩ := parameter r hr
  obtain ⟨l,hl⟩ := exists_nat_gt ((12*(cost k:ℝ)+30)/(2*δ))
  filter_upwards [eventually_ge_atTop (threshold k),eventually_ge_atTop l] with m hm hm' T z ht C hc
  have hx : (12*(cost k:ℝ)+30)/(2*δ) < m := hl.trans_le (by exact_mod_cast hm')
  have hy : 2*(vertices T).card+12*cost k+30 ≤ m := by
    have hz := (div_lt_iff₀ (show 0 < 2*δ by positivity)).mp hx
    exact_mod_cast (show 2*((vertices T).card:ℝ)+12*(cost k:ℝ)+30 ≤ m by linarith only [ht,hz])
  exact Panels.coefficient hk hb hm (by omega) (restricted T z hy) (half_free (by omega)) hc

end QGCT.Quantum.Shield
