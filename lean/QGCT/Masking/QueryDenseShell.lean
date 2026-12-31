module

public import QGCT.Masking.QueryDenseEntropy

/-!
# How rare are the exceptions on an edit sphere?

Outside a global set of at most 2^o(m) tables, every perturbation
is hard throughout the prescribed neighborhood. Every sphere of
radius m contains at least 2^m elements in this range.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise Filter
open scoped Classical

namespace Coherent.Dense

variable {n m k : ℕ} {a u : ℝ}

def weak (n : ℕ) (u : ℝ) := {f : BooleanFunction n | ¬ Strong f u}

def exponent (n : ℕ) (u : ℝ) := n+1+(capacity n (lower u n)+1)+(n+1)*lower u n

theorem weak_bound (hu : 1 < u) (he : u^2 < 2) (n : ℕ) :
    (weak n u).ncard ≤ 2^exponent n u := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  let v := fun (j : BitString n × Bool) h => Variant h j.1 j.2
  obtain ⟨hc,hp⟩ := cap_lower hu he n
  apply le_trans _ (buffer_card (r := lower u n) _ v (both_count hc hp) hd)
  apply Set.ncard_mono
  intro f hf
  by_contra hx
  apply hf
  intro x b y hy
  rw [variant_edits] at hy
  have hh : y ∉ {w : BooleanFunction n | Moments.Small (lower u n) w} ∪ {w | Cheap ⌊u^n⌋₊ w} := by
    intro hw
    exact hx (contained _ v (j := (x,b)) hw hy)
  exact ⟨lt_of_not_ge (fun h => hh (Or.inl h)),lt_of_not_ge (fun h => hh (Or.inr h))⟩

theorem exponent_small (hu : 1 < u) (he : u^2 < a) (j : ℕ) :
    ∀ᶠ n in atTop, j * exponent n u ≤ ⌊a^n⌋₊ := by
  obtain ⟨v,hv,hl⟩ := exists_between he
  have hp : 0 < v := lt_of_le_of_lt (sq_nonneg _) hv
  filter_upwards [capacity_bound hu hv,growth (D := fun _ => j) (by fun_prop) hp hl] with n hn hh
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hn.le).trans
    (Nat.floor_le (by positivity))) (by positivity)).trans hh

theorem rare (hu : 1 < u) (he : u^2 < a) (ha : a < 2) {j : ℕ} (hj : 0 < j) :
    ∀ᶠ n in atTop, (weak n u).ncard ≤ 2^(⌊a^n⌋₊/j) := by
  filter_upwards [exponent_small hu he j] with n hn
  apply (weak_bound hu (he.trans ha) n).trans
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hj).mpr (by rwa [mul_comm]))

theorem sphere_large (g : BooleanFunction n) (hm : 2*m ≤ 2^n) :
    2^m ≤ #(sphere g m) := by
  rw [sphere_card]
  exact blocks_choose (by decide) hm

theorem strong_exists (g : BooleanFunction n) (hm : 2*m ≤ 2^n)
    (hw : (weak n u).ncard ≤ 2^k) (hk : k < m) :
    ∃ f, edits f g = m ∧ Strong f u := by
  by_contra! h
  have hv : (↑(sphere g m) : Set (BooleanFunction n)) ⊆ weak n u :=
    fun f hf => h f (mem_filter.mp hf).2
  have hh := (Set.ncard_mono hv).trans hw
  rw [Set.ncard_coe_finset] at hh
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).not_ge ((sphere_large g hm).trans hh)

theorem strong_blind {I : Type*} [Fintype I] (P : Panel n I) (cycles : I → ℕ)
    (g : BooleanFunction n) (hm : 2*m ≤ 2^n) (hw : (weak n u).ncard ≤ 2^k)
    (hk : k < m) (hp : 16*m*work P cycles < 2^n) :
    ∃ f, edits f g = m ∧ Strong f u ∧
      ∀ i, distance (P.test i) (cycles i) g f < P.gap i := by
  obtain ⟨f,hf,hg,hh⟩ := blind P cycles g (b := 1) hw (by simpa using hk)
    (by simpa using hm) hp
  exact ⟨f,hf,of_not_not hg,hh⟩

end Coherent.Dense

end QGCT.Masking
