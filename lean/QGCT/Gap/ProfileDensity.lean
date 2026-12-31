module

public import QGCT.Gap.ProfileConvergence
public import QGCT.Gap.ProfileAbundance

/-!
# Cheap executions must contain many hidden insertions

Outside an explicit exceptional set, every reserve-restoring execution
satisfies a simultaneous tradeoff between ordinary gates and invisible
insertions. There is no restriction on the reserve size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d t m a K : ℕ} {S : Pool n} {f : BooleanFunction n}

def Below (d t K : ℕ) (S : Pool n) : Prop :=
  ∃ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k ∧
    Mixed d (Z+k • {∅}) (Z+k • {S}) g r ∧ (t+1)*g+r < k*(t+1)*K

theorem below_iff : Below d t K S ↔ sensitiveRate d t S < K := by
  constructor
  · rintro ⟨Z,k,g,r,hk,h,hr⟩
    have hh : ((t : ℝ)+1)*g+r < (k : ℝ)*(t+1)*K := by exact_mod_cast hr
    exact lt_of_not_ge fun hu => hh.not_ge ((mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (h.hidden_rate t))
  intro h
  obtain ⟨b,hb,p,_,he,Z,k,g,r,hk,hr,hh⟩ := sensitive_certificate d t S
  rw [← he,div_lt_iff₀ (Nat.cast_pos.mpr hb)] at h
  have hl : p.value S < K*b := by exact_mod_cast h
  refine ⟨Z,k,g,r,hk,hr,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  rw [← hh,Nat.mul_assoc _ K]
  exact Nat.mul_lt_mul_of_pos_left hl (by positivity)

theorem regularSize_eq_rate (d t : ℕ) (f : BooleanFunction n) :
    regularSize d t f = ⌈sensitiveRate d t {f}⌉₊ := by
  apply le_antisymm
  · apply regularSize_le
    intro b p hp
    by_cases hb : 0 < b
    · have hh := (hp.rate_le hb {f}).trans (Nat.le_ceil _)
      exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hb)).mp hh
    simpa [Nat.eq_zero_of_not_pos hb] using p.circuit_bound f
  obtain ⟨b,hb,p,hp,he,_⟩ := sensitive_certificate d t {f}
  rw [Nat.ceil_le,← he,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast regular_bound d t f b p hp

theorem Abundant.few_below (h : Abundant n d t K) :
    (univ.filter fun f : BooleanFunction n => Below d t K {f}).card ≤ n+2^(2^n/2) := by
  obtain ⟨b,hb,p,hp,hh⟩ := h
  apply (card_le_card ?_).trans hh
  intro f hf
  obtain ⟨hu,Z,k,g,r,_,hm,hr⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hu,lt_of_not_ge fun hl => hr.not_ge (hm.hidden_lower hp hb hl)⟩

theorem hidden_abundance (hn : 10 ≤ n) (hd : m+a+slack n d ≤ d)
    (hl : 2*(m+a)+slack n d ≤ n) :
    (univ.filter fun f : BooleanFunction n => Below d (2^a-1) (2^m) {f}).card ≤
      n + 2^(2^n/2) :=
  (sensitive_abundance hn hd hl).few_below

theorem hidden_tradeoff (hn : 10 ≤ n) (hd : m+1+a+slack n d ≤ d)
    (hl : 2*(m+1+a)+slack n d ≤ n) :
    ∃ E : Finset (BooleanFunction n), E.card ≤ n + 2^(2^n/2) ∧
      ∀ f ∉ E, ∀ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k →
        Mixed d (Z+k • {∅}) (Z+k • {{f}}) g r →
        g ≤ k*2^m → k*2^(m+a) ≤ r := by
  refine ⟨_,hidden_abundance hn hd hl,?_⟩
  intro f hf Z k g r hk hm hg
  have hu : k*(2^a-1+1)*2^(m+1) ≤ (2^a-1+1)*g+r :=
    le_of_not_gt fun h => hf (mem_filter.mpr ⟨mem_univ _,Z,k,g,r,hk,hm,h⟩)
  rw [Nat.sub_add_cancel (Nat.two_pow_pos a),pow_succ] at hu
  rw [pow_add]
  linarith only [hu,Nat.mul_le_mul_left (2^a) hg]

end QGCT.Gap.Slices
