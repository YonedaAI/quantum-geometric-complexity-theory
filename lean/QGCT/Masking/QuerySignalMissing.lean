module

public import QGCT.Masking.QuerySignalOdd

/-!
# Balanced edit balls at every width missing an even observation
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

def penalty (W : Schedule) (r n : ℕ) := if Present W r n then 0 else 2^n

theorem Covered.missing_mass (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1) (hw : Free.Window X)
    (ha : 0 < a) (hb : 0 < b) (hv : 1 < v) (hv' : v < 2) (he : v*b < 2) (W : Schedule) :
    Mass α (pair (Mixed.Reads W a) M)
      (fun n => if Present W 0 n then 0 else ⌊v^n⌋₊) := by
  obtain ⟨D,hD,hd⟩ := hw
  obtain ⟨A,_,hW⟩ := wide hα
  refine ⟨fun _ => 5,by fun_prop,?_⟩
  filter_upwards [h,hd,Dense.growth (show PolynomiallyBounded (fun n => 32*(D n)^3)
    by fun_prop) (by positivity : 0<v*b) he,
    Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop)
      (by positivity : 0<v) hv',hW,eventually_ge_atTop 1] with n hn hu hh hr' hW hn'
  by_cases hp : Present W 0 n
  · rw [ite_eq_left hp]
    refine ⟨{emptyTable n},emptyTable n,by simp,(zero_size n).trans (by decide),
      Tree.fixed (P := (chart_of_le (within hl n)).some) (fun _ _ _ => rfl),by simp,?_⟩
    rintro _ (rfl : _ = _) _ (rfl : _ = _)
    constructor
    · intro d c hc xs
      rw [sub_self,abs_zero,zero_div]
      positivity
    apply hn
    intro t c hc E
    rw [Dense.distance,sub_self,abs_zero,zero_div]
    positivity
  rw [ite_eq_right hp]
  cases n with
  | zero => omega
  | succ n =>
    let S := {f : BooleanFunction n | Noise.edits f (emptyTable n) ≤ ⌊v^(n+1)⌋₊}
    have hm : 0 < width α (n+1) := by
      by_contra! hx
      rw [Nat.eq_zero_of_le_zero hx,zero_mul] at hW
      omega
    have hr := Nat.floor_le (by positivity : 0 ≤ v^(n+1))
    have hs : ⌊v^(n+1)⌋₊ ≤ 2^n := by
      push_cast at hr'
      rw [pow_succ (2:ℝ) n] at hr'
      exact_mod_cast hr.trans (show v^(n+1) ≤ 2^n by linarith only [hr'])
    refine ⟨balance '' S,balance (emptyTable n), Set.mem_image_of_mem _ (by simp [S,Noise.edits]),
      (Magnitude.balanced_size _).trans (Nat.add_le_add_right (zero_size n) 4),
      leading_tree hm (within hl (n+1)),?_,?_⟩
    · rw [Set.ncard_image_of_injective _ (Noise.balance_injective n)]
      exact Noise.edits_card _ hs
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    refine ⟨odd_reads ha hp f g,hn _ _ ?_⟩
    intro t c hc
    rcases Nat.eq_zero_or_pos c with rfl|hc'
    · exact Free.any_zero (by positivity)
    obtain ⟨ht,hc''⟩ := hu t c hc hc'
    apply balanced_half hb hf hg ht hc''
    rw [mul_pow] at hh
    push_cast at hh
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity))
      (by positivity)).trans hh

theorem Covered.missing (h : Covered X b M) (hα : 0 < α) (hl : α ≤ 1) (hw : Free.Window X)
    (ha : 0 < a) (hb : 0 < b) (he : b < 2) (W : Schedule) :
    ∃ L, Mass α (pair (Mixed.Reads W a) M) L ∧ ∃ c : ℕ,
      ∀ᶠ n in atTop, penalty W 0 n ≤ (L n+2)^c := by
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2)
    ((one_lt_div hb).mpr he))
  obtain ⟨hr,ht⟩ := lt_min_iff.mp hv'
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt 2 hv
  refine ⟨_,h.missing_mass hα hl hw ha hb hv hr ((lt_div_iff₀ hb).mp ht) W,
    c,Eventually.of_forall ?_⟩
  intro n
  unfold penalty
  split
  · exact Nat.zero_le _
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hc.le n
  rw [Dense.swapped v] at hh
  have hu : v^n ≤ (⌊v^n⌋₊:ℝ)+2 := by linarith only [Nat.lt_floor_add_one (v^n)]
  exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) hu c)

end Coherent.Quotients.Fusion

end QGCT.Masking
