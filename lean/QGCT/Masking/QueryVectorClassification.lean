module

public import QGCT.Masking.QueryVectorSufficient

/-!
# The sharp preservation law for arbitrary output arity and shared resource scales
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

/-- Except when the rate or the exact order clears the threshold, all
active widths must support the full truth-table scale. With zero exact
sites there is a further condition on the number of output coordinates
that could be split by the unresolved rows. -/
theorem Mode.classification (π : Mode) (hA : Base A) (W : ℕ → ℕ)
    (hα : 0<α) (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α≤b) (hu : 0<u) (ha : 0<a)
    (hs : u*a<(2:ℝ)^α) : π.Retained A W α k v b u a ↔
      2≤v*b ∨ 4≤k ∨ FullOn A W ∧ (0<k ∨ Capacity A W v b) := by
  have hv' := zero_lt_one.trans hv
  have hb' := (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα).trans_le hb
  have hb'' := zero_lt_one.trans hb'
  constructor
  · intro h
    rcases h.necessary hA hα hl hv' hb'' hu ha hs with hr|hk|ht
    · exact Or.inl hr
    · exact Or.inr (Or.inl hk)
    refine Or.inr (Or.inr ⟨ht,?_⟩)
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact Or.inr (h.capacity hA hl.le hv.le hb'.le hu ha
        ((hs.le.trans hb).trans (le_mul_of_one_le_left hb''.le hv.le)))
    exact Or.inl hk
  intro h
  by_cases hr : 2≤v*b ∨ 4≤k
  · exact π.positive hA W hα hl hv hb hr u a
  push Not at hr
  obtain ⟨ht,hc⟩ := (h.resolve_left hr.1.not_ge).resolve_left hr.2.not_ge
  exact π.enough hA hv hb' hr.1.le ht hc

theorem Mode.subfull (π : Mode) (hA : Base A) (hf : Subfull A) (W : ℕ → ℕ)
    (hα : 0<α) (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α≤b) (hu : 0<u) (ha : 0<a)
    (hs : u*a<(2:ℝ)^α) : π.Retained A W α k v b u a ↔
      2≤v*b ∨ 4≤k ∨ (∀ᶠ n in atTop, W n=0) := by
  rw [π.classification hA W hα hl hv hb hu ha hs]
  apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨d,hd⟩,_⟩
    filter_upwards [hd,hf d] with n hn hh
    by_contra he
    rw [ite_eq_right he] at hn
    exact hh.not_ge hn
  intro he
  refine ⟨⟨0,?_⟩,Or.inr ⟨0,?_⟩⟩
  · filter_upwards [he] with n hn
    simp [hn]
  filter_upwards [he] with n hn
  simp [hn]

/-- For polynomial cost with infinitely many positive output arities there
are just two thresholds, with both endpoints included. -/
theorem Mode.polynomial (π : Mode) (hw : ∃ᶠ n in atTop, 0<W n)
    (hα : 0<α) (hl : α<1) (hv : 1<v) (hb : (2:ℝ)^α≤b) (hu : 0<u) (ha : 0<a)
    (hs : u*a<(2:ℝ)^α) : π.Retained id W α k v b u a ↔ 2≤v*b ∨ 4≤k := by
  rw [π.subfull (A:=id) (Eventually.of_forall fun _ => le_rfl) power_domination W
    hα hl hv hb hu ha hs]
  have hh : ¬∀ᶠ n in atTop, W n=0 := fun h => hw (h.mono fun _ he => by omega)
  simp only [hh,or_false]

theorem modes_iff (hA : Base A) (W : ℕ → ℕ) (hα : 0<α) (hl : α<1) (hv : 1<v)
    (hb : (2:ℝ)^α≤b) (hu : 0<u) (ha : 0<a) (hs : u*a<(2:ℝ)^α) :
    Mode.gates.Retained A W α k v b u a ↔ Mode.prices.Retained A W α k v b u a := by
  rw [Mode.gates.classification hA W hα hl hv hb hu ha hs,
    Mode.prices.classification hA W hα hl hv hb hu ha hs]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
