module

public import QGCT.Quantum.SatFlowOrbit

/-!
# How many genuinely shared gates must vary on one orbit?
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

variable {I K K' : Type} [Fintype I] {Z : BitString n → I}
    {θ : BitString n → K} {φ : BitString n → K'}

lemma compress (h : ∀ x y, Z x = Z y → φ x = φ y → θ x = θ y) :
    conditional θ Z ≤ conditional φ Z := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (2:ℝ)^n)
  refine sum_le_sum fun i _ => ?_
  unfold info
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply sub_le_sub_left
  refine sum_le_sum fun x hx => Real.log_le_log (by exact_mod_cast level_pos φ hx) ?_
  apply Nat.cast_le.mpr
  refine card_le_card fun y hy => ?_
  obtain ⟨hy,hφ⟩ := level_mem.mp hy
  exact level_mem.mpr ⟨hy,h y x ((mem_block.mp hy).trans (mem_block.mp hx).symm) hφ⟩

def variations (C : Circuit signature L 1) (d : BitString (Span b) → BitString L)
    (f : Dictionary b) (a : Inventory b) :=
  (roots C).filter fun w => ∃ x y : BitString (Count b), inventory x = a ∧ inventory y = a ∧
    observe C (bind d f) w x ≠ observe C (bind d f) w y

lemma variation_shared (hs : Specializes b d) (hc : ComputesSAT C) (a : Inventory b) :
    variations C d f a ⊆ (shared C).image Wire.gate := by
  intro w hw
  obtain ⟨hw,x,y,hx,hy,hne⟩ := mem_filter.mp hw
  rcases mem_insert.mp hw with rfl|hg
  · have he := hs.response hc f
    have hxy : response C (bind d f) x = response C (bind d f) y := by
      rw [he,same_answers (hx.trans hy.symm)]
    exact (hne hxy).elim
  exact hg

lemma records_in_orbit (C : Circuit signature L 1) (d : BitString (Span b) → BitString L)
    (f : Dictionary b) (a : Inventory b) :
    ((block inventory a).image (sharedRecord C d f)).card ≤ 2^(variations C d f a).card := by
  let Q := variations C d f a
  let p (s : ↥(roots C) → Bool) (q : ↥Q) := s ⟨q.1,(mem_filter.mp q.property).1⟩
  have ht : (univ : Finset (↥Q → Bool)).card = 2^Q.card := by simp
  rw [← ht]
  refine card_le_card_of_injOn p (fun _ _ => mem_univ _) ?_
  intro s hs t ht he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  funext w
  by_contra h
  have hw : w.1 ∈ Q := mem_filter.mpr ⟨w.property,x,y,mem_block.mp hx,mem_block.mp hy,h⟩
  exact h (congrFun he ⟨w.1,hw⟩)

lemma conditional_size [DecidableEq K]
    (h : ∀ i, ((block Z i).image θ).card ≤ 2^k) :
    conditional θ Z ≤ k := by
  apply conditional_support
  intro i
  convert h i using 1
  congr 2
  exact Subsingleton.elim _ _

theorem order_support (h : ∀ a, (variations C d f a).card ≤ k) :
    orderInfo C d f ≤ k :=
  conditional_size (θ:=sharedRecord C d f) (Z:=inventory) fun a => (records_in_orbit C d f a).trans
    (Nat.pow_le_pow_right (by decide) (h a))

/-- A single orbit requires many distinct shared transcripts and many
varying gates, even allowing an independent exceptional set per orbit. -/
theorem orbit_witness (hs : Specializes b d) (hc : ComputesSAT C) (h : k < orderInfo C d f) :
    ∃ a, 2^k < ((block inventory a).image (sharedRecord C d f)).card ∧
      k < (variations C d f a).card ∧ variations C d f a ⊆ (shared C).image Wire.gate := by
  have hw : ∃ a, 2^k < ((block inventory a).image (sharedRecord C d f)).card := by
    by_contra! hu
    exact h.not_ge (conditional_size (θ:=sharedRecord C d f) (Z:=inventory) hu)
  obtain ⟨a,ha⟩ := hw
  exact ⟨a,ha,lt_of_not_ge fun e => ha.not_ge ((records_in_orbit C d f a).trans
    (Nat.pow_le_pow_right (by decide) e)),variation_shared hs hc a⟩

end QGCT.Quantum.SatFlow
