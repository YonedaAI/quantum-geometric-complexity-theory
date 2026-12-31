module

public import QGCT.Catalog.Extension

/-!
# An exact width plateau for arbitrary legal low prices

Compress all layers below four blocks by indexing the small requests.
Above that cutoff the extension reproduces each true threshold family
with a fixed shift in its label. The global witness for width has to
lie in this second range.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Tail

variable {b R : ℕ}

/-- One layer described by a list of principal ideals. -/
def AtMost (p : Price m) (r b : ℕ) :=
  ∃ U : Fin (2^b) → Pool m, ∀ S, p.value S ≤ r ↔ ∃ i, S ⊆ U i

/-- Existence of a budget common to all thresholds below the given cap. -/
def Fits (p : Price m) (R b : ℕ) :=
  ∀ a : Fin R, AtMost p a.val b

theorem fits_iff (p : Price m) (R b : ℕ) :
    Fits p R b ↔ ∃ T : Fin R → Fin (2^b) → Pool m,
      ∀ a S, min (p.value S) R ≤ a.val ↔ ∃ i, S ⊆ T a i := by
  constructor
  · intro h
    unfold Fits AtMost at h
    choose T hT using h
    refine ⟨T, fun a S => ?_⟩
    rw [← hT a S]
    omega
  rintro ⟨T,hT⟩ a
  refine ⟨T a, fun S => ?_⟩
  rw [← hT a S]
  omega

theorem optimal_fits (m R b : ℕ) :
    Fits (optimalPrice m) R b ↔ menuWidth m R ≤ b := by
  rw [fits_iff]
  exact thresholds_iff m R b

theorem at_most_congr {p q : Price m} (h : ∀ S, p.value S ≤ r ↔ q.value S ≤ k) :
    AtMost p r b ↔ AtMost q k b := by
  unfold AtMost
  simp only [h]

theorem AtMost.widen {p : Price m} (h : AtMost p r b) (hb : b ≤ k) :
    AtMost p r k := by
  obtain ⟨T,hT⟩ := h
  let index (i : Fin (2^k)) : Fin (2^b) :=
    if hi : i.val < 2^b then ⟨i.val,hi⟩ else ⟨0,Nat.pow_pos (by decide)⟩
  refine ⟨T ∘ index, fun S => ?_⟩
  rw [hT S]
  constructor
  · rintro ⟨j,hj⟩
    let i := j.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have he : index i = j := by
      unfold index
      split
      · rfl
      rename_i hn
      exact False.elim (hn j.isLt)
    exact ⟨i,by simpa only [Function.comp_apply,he] using hj⟩
  rintro ⟨i,hi⟩
  exact ⟨index i,hi⟩

theorem at_top (m b : ℕ) (hr : 2^(2^m)-m ≤ r) :
    AtMost (optimalPrice m) r b := by
  refine ⟨fun _ => Set.univ, fun S => ⟨fun _ =>
    ⟨⟨0,Nat.pow_pos (by decide)⟩,Set.subset_univ S⟩,fun _ => ?_⟩⟩
  apply ((optimalPrice m).mono (Set.subset_univ S)).trans
  change poolCost (Set.univ : Pool m) ≤ r
  have := universe_cost m
  omega

theorem low_fits (hm : 14 ≤ m) (p : Price m) (hb : 15 * block m ≤ b)
    (hs : ∀ S, p.value S ≤ r → S.ncard ≤ 5 * block m) :
    AtMost p r b := by
  let D := {S : Pool m | p.value S ≤ r}
  have hz : (∅ : Pool m) ∈ D :=
    (p.mono (Set.empty_subset (inputs m))).trans (p.free.le.trans (Nat.zero_le _))
  have hD : D ⊆ Small (BooleanFunction m) (5 * block m) := fun S hS => hs S hS
  have hc : Fintype.card D ≤ 2^b :=
    (Fintype.card_le_of_injective (Set.inclusion hD) (Set.inclusion_injective hD)).trans
      ((low_count hm).trans (Nat.pow_le_pow_right (by decide) hb))
  let e := Fintype.equivFin D
  let T (i : Fin (2^b)) : D :=
    if hi : i.val < Fintype.card D then e.symm ⟨i.val,hi⟩ else ⟨∅,hz⟩
  refine ⟨fun i => (T i).val, fun S => ?_⟩
  constructor
  · intro hS
    let s : D := ⟨S,hS⟩
    let i := (e s).castLE hc
    have hi : T i = s := by
      unfold T
      rw [dite_eq_left (show i.val < Fintype.card D from (e s).isLt)]
      exact e.symm_apply_apply s
    exact ⟨i,by change S ⊆ (T i).val; rw [hi]⟩
  rintro ⟨i,hi⟩
  exact (p.mono hi).trans (T i).property

theorem low_optimal (hm : 14 ≤ m) (hb : 15 * block m ≤ b) (hr : r < 4 * block m) :
    AtMost (optimalPrice m) r b := by
  apply low_fits hm _ hb
  intro S hS
  change poolCost S ≤ r at hS
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  have := pool_card_le S
  omega

theorem low_extended (hm : 14 ≤ m) (p : Price m) (hb : 15 * block m ≤ b)
    (hr : r < 2 * block m) : AtMost (extend p) r b := by
  apply low_fits hm _ hb
  intro S hS
  rw [pointwise] at hS
  have := margin hm
  have := Nat.lt_two_pow_self (n := m)
  have := pool_card_le S
  omega

theorem upper_iff (p : Price m) (hr : 2 * block m ≤ r) :
    AtMost (extend p) r b ↔ AtMost (optimalPrice m) (r + 2 * block m) b :=
  at_most_congr (fun S => same_upper p S hr)

/-- Exact equality of optimal common binary widths, for *every* initial price. -/
theorem exact_width (hm : 14 ≤ m) (hr : 2^(2^m)-m ≤ R) (p : Price m) :
    Fits (extend p) R b ↔ menuWidth m R ≤ b := by
  have hw := below_width hm hr
  constructor
  · intro h
    have hu : menuWidth m R ≤ max b (15 * block m) := by
      apply (optimal_fits _ _ _).mp
      intro a
      by_cases ha : a.val < 4 * block m
      · exact low_optimal hm (le_max_right _ _) ha
      have he := h ⟨a.val - 2 * block m,by omega⟩
      have ht := (upper_iff p (r := a.val - 2 * block m) (by omega)).mp he
      rw [Nat.sub_add_cancel (by omega)] at ht
      exact ht.widen (le_max_left _ _)
    omega
  intro h a
  by_cases ha : a.val < 2 * block m
  · exact low_extended hm p (by omega) ha
  apply (upper_iff p (by omega)).mpr
  by_cases hk : a.val + 2 * block m < R
  · exact (optimal_fits _ _ _).mpr h ⟨_,hk⟩
  exact at_top _ _ (by omega)

end Tail

end QGCT.Catalog
