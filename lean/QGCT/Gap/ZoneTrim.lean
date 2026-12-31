module

public import QGCT.Gap.ZoneAccess

/-!
# Removing states that cannot be prepared

If every move on the retained states stays inside whenever its
result was allowed, the price can be saturated on the discarded
states. Apply this to reachability with finitely many auxiliary
empty slots.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

variable {E : Set (Pool n)}

def sat (E : Set (Pool n)) (q : Pool n → ℚ) (r : ℚ) (S : Pool n) :=
  if S ∈ E then min r (q S) else r

theorem sat_out (hs : S ∉ E) : sat E q r S = r := ite_eq_right hs

theorem sat_in (hs : S ∈ E) : sat E q r S = min r (q S) := ite_eq_left hs

theorem sat_le : sat E q r S ≤ r := by
  unfold sat
  split
  · exact min_le_left _ _
  · exact le_rfl

namespace Wall

variable (h : Wall D q r) (hc : Closed D E)

include h hc

theorem sat_mono : Monotone (sat E q r) := by
  intro S T he
  by_cases ht : T ∈ E
  · rw [sat_in (hc.lower ht he),sat_in ht]
    exact min_le_min le_rfl (h.legal.mono he)
  rw [sat_out ht]
  exact sat_le

omit hc in
theorem sat_below (he : S ∈ D → S ∈ E) : sat E q r S ≤ q S := by
  by_cases hs : S ∈ E
  · rw [sat_in hs]; exact min_le_right _ _
  exact sat_le.trans (h.outside _ (mt he hs))

theorem restrict : Wall E (sat E q r) r where
  toDown := hc.toDown
  zero := by rw [sat_in hc.empty,h.zero,min_eq_right h.positive.le]
  positive := h.positive
  outside := fun _ hs => (sat_out hs).ge
  legal := {
    free := by
      rw [sat_in hc.initial,sat_in hc.empty]
      exact min_le_min le_rfl h.legal.free
    mono := h.sat_mono hc
    square S T := by
      have ml := h.sat_mono hc (Set.inter_subset_left : S ∩ T ⊆ S)
      have mr := h.sat_mono hc (Set.inter_subset_right : S ∩ T ⊆ T)
      have mu : sat E q r (S ∪ T) ≤ r := sat_le
      by_cases hs : S ∈ E
      · by_cases ht : T ∈ E
        · simp only [sat_in hs,sat_in ht] at ml mr ⊢
          by_cases es : r ≤ q S
          · rw [min_eq_left es]; exact add_le_add mu mr
          by_cases et : r ≤ q T
          · rw [min_eq_left et,add_comm _ r]; exact add_le_add mu ml
          rw [min_eq_right (le_of_not_ge es),min_eq_right (le_of_not_ge et)]
          have hi := hc.lower hs (Set.inter_subset_left : S ∩ T ⊆ S)
          exact (add_le_add (h.sat_below (hc.union hs ht))
            (h.sat_below (fun _ => hi))).trans (h.legal.square S T)
        rw [sat_out ht,add_comm _ r]
        exact add_le_add mu ml
      rw [sat_out hs]
      exact add_le_add mu mr
    step S o v hv := by
      by_cases hs : S ∈ E
      · rw [sat_in hs]
        by_cases es : r ≤ q S
        · rw [min_eq_left es]
          exact sat_le.trans (le_add_of_nonneg_right zero_le_one)
        rw [min_eq_right (le_of_not_ge es)]
        exact (h.sat_below (hc.gate o v hs hv)).trans (h.legal.step S o v hv)
      rw [sat_out hs]
      exact sat_le.trans (le_add_of_nonneg_right zero_le_one)
  }

end Wall

structure Region (D : Set (Pool n)) (s : ℕ) (q : Pool n → ℚ) : Prop extends FiniteWall D s q where
  prepare : Prepared D

theorem FiniteWall.region (h : FiniteWall D s q) :
    Region (reachable D) s (sat (reachable D) q s) where
  toWall := h.restrict h.toDown.closure
  card := (Nat.card_le_card_of_injective (Set.inclusion subset)
    (Set.inclusion_injective subset)).trans h.card
  small S hs := h.small S hs.1
  prepare := h.toDown.prepared

theorem region (n : ℕ) (hs : 0 < s) : ∃ D : Set (Pool n), ∃ q, Region D s q := by
  obtain ⟨D,q,h⟩ := finite_wall n hs
  exact ⟨_,_,h.region⟩

end QGCT.Gap.Library.Zone
