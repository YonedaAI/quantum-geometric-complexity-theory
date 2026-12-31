module

public import QGCT.Batch.Rows
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-!
# Exact finite elimination over the rationals

Eliminating one state pairs each lower bound on its price with each upper
bound. The cross-multipliers are natural counts, preserving operational
certificates. Either side of the interval may be empty. All conclusions
hold simultaneously for every rational target score.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Finset

variable {α : Type*}

/-- A common cut between two finite families of bounds. -/
theorem finite_cut (L U : Finset α) (a b : α → ℚ)
    (h : ∀ l ∈ L, ∀ u ∈ U, a l ≤ b u) :
    ∃ z : ℚ, (∀ l ∈ L, a l ≤ z) ∧ (∀ u ∈ U, z ≤ b u) := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by simp⟩
    obtain ⟨u, _, hu⟩ := U.exists_min_image b hU
    exact ⟨b u, by simp, hu⟩
  obtain ⟨l, hl, hm⟩ := L.exists_max_image a hL
  exact ⟨a l, hm, h l hl⟩

namespace Row

abbrev System (α : Type*) := Finset (Row α)

def Sat (B : System α) (p : α → ℚ) (r : ℚ) : Prop := ∀ l ∈ B, l.eval p r ≤ 0

def Possible (B : System α) (r : ℚ) : Prop := ∃ p, Sat B p r

variable [DecidableEq α]

def lower (B : System α) (x : α) := B.filter fun l => l.coeff x < 0
def upper (B : System α) (x : α) := B.filter fun l => 0 < l.coeff x

def cancel (x : α) (l u : Row α) := (l.scale (u.pos x)).plus (u.scale (l.neg x))

def project (B : System α) (x : α) : System α :=
  B.filter (fun l => l.coeff x = 0) ∪
    ((lower B x) ×ˢ (upper B x)).image (fun lu => cancel x lu.1 lu.2)

variable {B : System α} {x : α} {p : α → ℚ} {r : ℚ}

theorem cancel_eval {l u : Row α} (hl : l.coeff x < 0) (hu : 0 < u.coeff x) :
    (cancel x l u).eval p r =
      u.coeff x * l.eval p r + -l.coeff x * u.eval p r := by
  rw [cancel, eval_plus, eval_scale, eval_scale, pos_eq hu, neg_eq hl]

theorem cancel_zero {l u : Row α} (hl : l.coeff x < 0) (hu : 0 < u.coeff x) :
    (cancel x l u).coeff x = 0 := by
  rw [cancel, coeff_plus, coeff_scale, coeff_scale, pos_eq hu, neg_eq hl]
  ring

theorem project_induction {P : Row α → Prop} {m : Row α} (hm : m ∈ project B x)
    (hz : ∀ l ∈ B, l.coeff x = 0 → P l)
    (hc : ∀ l ∈ B, l.coeff x < 0 → ∀ u ∈ B, 0 < u.coeff x → P (cancel x l u)) : P m := by
  rcases mem_union.mp hm with h | h
  · exact hz m (mem_filter.mp h).1 (mem_filter.mp h).2
  obtain ⟨⟨l, u⟩, hlu, rfl⟩ := mem_image.mp h
  obtain ⟨hl, hu⟩ := mem_product.mp hlu
  exact hc l (mem_filter.mp hl).1 (mem_filter.mp hl).2 u (mem_filter.mp hu).1 (mem_filter.mp hu).2

theorem project_sat (h : Sat B p r) (x : α) : Sat (project B x) p r := by
  intro m hm
  apply project_induction hm
  · exact fun l hl _ => h l hl
  intro l hl hn u hu hp
  rw [cancel_eval hn hp]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le (h l hl))
    (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hn.le) (h u hu))

theorem lift_sat (h : Sat (project B x) p r) : ∃ z, Sat B (shift p x z) r := by
  let a := fun l : Row α => l.eval p r / -l.coeff x
  let b := fun u : Row α => -u.eval p r / u.coeff x
  have hc : ∀ l ∈ lower B x, ∀ u ∈ upper B x, a l ≤ b u := by
    intro l hl u hu
    have hn := (mem_filter.mp hl).2
    have hp := (mem_filter.mp hu).2
    have hm : cancel x l u ∈ project B x :=
      mem_union_right _ (mem_image.mpr ⟨(l, u), mem_product.mpr ⟨hl, hu⟩, rfl⟩)
    have ht := h _ hm
    rw [cancel_eval hn hp] at ht
    apply (div_le_div_iff₀ (neg_pos.mpr hn) hp).mpr
    linarith
  obtain ⟨z, hl, hu⟩ := finite_cut _ _ a b hc
  refine ⟨z, fun m hm => ?_⟩
  rw [eval_shift]
  rcases lt_trichotomy (m.coeff x) 0 with hn | hz | hp
  · have ht := (div_le_iff₀ (neg_pos.mpr hn)).mp (hl m (mem_filter.mpr ⟨hm, hn⟩))
    linarith
  · rw [hz, zero_mul, add_zero]
    exact h m (mem_union_left _ (mem_filter.mpr ⟨hm, hz⟩))
  · have ht := (le_div_iff₀ hp).mp (hu m (mem_filter.mpr ⟨hm, hp⟩))
    linarith

theorem possible_project (B : System α) (x : α) (r : ℚ) :
    Possible (project B x) r ↔ Possible B r := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨z, hz⟩ := lift_sat h
    exact ⟨shift p x z, hz⟩
  · rintro ⟨p, h⟩
    exact ⟨p, project_sat h x⟩

/-- Eliminate any prescribed finite set of state prices. -/
theorem eliminate (R : Rules α) (s t : α) (B : System α)
    (h : ∀ l ∈ B, Certified R s t l) (D : Finset α) :
    ∃ C : System α, (∀ l ∈ C, Certified R s t l) ∧
      (∀ l ∈ C, ∀ x ∈ D, l.coeff x = 0) ∧ (∀ r, Possible C r ↔ Possible B r) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨B, h, by simp, fun _ => Iff.rfl⟩
  | @insert x D _ ih =>
    obtain ⟨C, hc, hz, hu⟩ := ih
    refine ⟨project C x, ?_, ?_, fun r => (possible_project C x r).trans (hu r)⟩
    · intro m hm
      apply project_induction hm
      · exact fun l hl _ => hc l hl
      exact fun l hl _ u hu _ => ((hc l hl).scale _).plus ((hc u hu).scale _)
    · intro m hm y hy
      apply project_induction hm
      · intro l hl he
        rcases mem_insert.mp hy with rfl | hd
        · exact he
        exact hz _ hl _ hd
      intro l hl hn u hu hp
      rcases mem_insert.mp hy with rfl | hd
      · exact cancel_zero hn hp
      rw [cancel, coeff_plus, coeff_scale, coeff_scale, hz _ hl _ hd, hz _ hu _ hd]
      simp

end Row

end QGCT.Batch
