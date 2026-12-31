module

public import QGCT.Masking.QueryProfileObstruction

/-!
# Pairwise ambiguity below inverse ambient table precision

A common edit ball around zero defeats every channel covered by a
polynomial window of coherent tests. Only the cheap central table
requires the structural promise in this obstruction.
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

open Noise (emptyTable)

theorem sparse_pair (hf : Noise.edits f (emptyTable n) ≤ r)
    (hg : Noise.edits g (emptyTable n) ≤ r) (t : ℕ) :
    Coherent.Close f g t (8*(t:ℝ)^2*r/2^n) := by
  intro Z _ z hz U A hs hA
  rw [div_mul_cancel₀ _ (by positivity)]
  apply (abs_sub_le _ (total (emptyTable n) z U A t) _).trans
  rw [abs_sub_comm (total (emptyTable n) z U A t)]
  have hp (v : BooleanFunction n) (hv : Noise.edits v (emptyTable n) ≤ r) :
      |total v z U A t - total (emptyTable n) z U A t| ≤ 4*(t:ℝ)^2*r :=
    (sparse_bound _ _ hz _ _ hs hA t).trans (by gcongr)
  linarith only [hp f hf,hp g hg]

theorem sparse_half (hb : 0 < b) (hf : Noise.edits f (emptyTable n) ≤ r)
    (hg : Noise.edits g (emptyTable n) ≤ r) (ht : t ≤ s) (hc : c ≤ s)
    (he : 16*(s:ℝ)^3*r*b^n ≤ 2^n) :
    Free.Agrees f g c t (1/(2*b^n)) := by
  apply (Free.of_close (sparse_pair hf hg t) c).mono
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (s:ℝ)*(8*(s:ℝ)^2*r)*(2*b^n) := by gcongr
    _ = 16*(s:ℝ)^3*r*b^n := by ring
    _ ≤ _ := he

theorem Covered.mass (h : Covered W b M) (hl : α ≤ 1) (hw : Free.Window W)
    (hb : 0 < b) (ha : 1 < a) (ha' : a < 2) (he : a*b < 2) :
    Mass α M (fun n => ⌊a^n⌋₊) := by
  obtain ⟨D,hD,hd⟩ := hw
  refine ⟨fun _ => 1,by fun_prop,?_⟩
  filter_upwards [h,hd,Dense.growth (show PolynomiallyBounded (fun n => 16*(D n)^3)
    by fun_prop) (by positivity : 0<a*b) he] with n hn hu hh
  let X := {f : BooleanFunction n | Noise.edits f (emptyTable n) ≤ ⌊a^n⌋₊}
  have hr := Nat.floor_le (by positivity : 0 ≤ a^n)
  have hr' : ⌊a^n⌋₊ ≤ 2^n := by
    exact_mod_cast hr.trans (pow_le_pow_left₀ (by positivity) ha'.le n)
  refine ⟨X,emptyTable n,by simp [X,Noise.edits],zero_size n,
    Tree.fixed (P := (chart_of_le (within hl n)).some) (fun _ _ _ => rfl),
    Noise.edits_card _ hr',?_⟩
  intro f hf g hg
  apply hn
  intro t c hc
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · exact Free.any_zero (by positivity)
  obtain ⟨ht,hc'⟩ := hu t c hc hp
  apply sparse_half hb hf hg ht hc'
  rw [mul_pow] at hh
  push_cast at hh
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity))
    (by positivity)).trans hh

theorem Covered.packing (h : Covered W b M) (hl : α ≤ 1) (hw : Free.Window W)
    (hb : 0 < b) (he : b < 2) :
    ∃ L, Mass α M L ∧ ∃ c : ℕ, ∀ᶠ n in atTop, 2^n ≤ (L n+2)^c := by
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2)
    ((one_lt_div hb).mpr he))
  obtain ⟨hr,ht⟩ := lt_min_iff.mp ha'
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt 2 ha
  refine ⟨_,h.mass hl hw hb ha hr ((lt_div_iff₀ hb).mp ht),c,Eventually.of_forall ?_⟩
  intro n
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hc.le n
  rw [Dense.swapped a] at hh
  have hu : a^n ≤ (⌊a^n⌋₊:ℝ)+2 := by linarith only [Nat.lt_floor_add_one (a^n)]
  exact_mod_cast hh.trans (pow_le_pow_left₀ (by positivity) hu c)

end Coherent.Quotients.Fusion

end QGCT.Masking
