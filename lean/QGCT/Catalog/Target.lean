module

public import QGCT.Catalog.Twelve

/-!
# Capping one prescribed target changes at most twelve pool prices

Outside the single-wire closure nothing changes. Inside the closure,
keep the full cost of constant-only subpools and impose a chosen floor
on how much of the ordinary computation must still be charged. The
price of the target itself becomes its cost truncated at the cap.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse Tail

variable {S T : Pool m} {f : BooleanFunction m}

theorem spare_step (f g : BooleanFunction m) (S : Pool m) :
    poolCost (insert g S ∩ spare f) ≤ poolCost (S ∩ spare f) + 1 := by
  by_cases hg : g ∈ spare f
  · obtain ⟨b,hb⟩ := hg.1
    apply le_trans ((optimalPrice m).mono (show insert g S ∩ spare f ⊆
      insert g (S ∩ spare f) from ?_))
    · subst g
      exact (optimalPrice m).step _ (.const b) Fin.elim0 (fun i => Fin.elim0 i)
    rintro u ⟨h|h,hu⟩
    · exact Or.inl h
    exact Or.inr ⟨h,hu⟩
  apply le_trans _ (Nat.le_succ _)
  apply (optimalPrice m).mono
  rintro u ⟨h|h,hu⟩
  · exact (hg (h ▸ hu)).elim
  exact ⟨h,hu⟩

def label (f : BooleanFunction m) (k : ℕ) (S : Pool m) :=
  if S ⊆ cone f then max (poolCost (S ∩ spare f)) (min (poolCost S) k) else poolCost S

theorem label_le (f : BooleanFunction m) (k : ℕ) (S : Pool m) :
    label f k S ≤ poolCost S := by
  unfold label
  split
  · exact max_le ((optimalPrice m).mono Set.inter_subset_left) (min_le_left _ _)
  exact le_rfl

theorem label_local (f : BooleanFunction m) (k : ℕ) : Local (label f k) where
  le := label_le f k
  mono S T h := by
    change label f k S ≤ label f k T
    by_cases ht : T ⊆ cone f
    · rw [label,label,ite_eq_left ht,ite_eq_left (h.trans ht)]
      exact max_le_max ((optimalPrice m).mono (fun _ hu => ⟨h hu.1,hu.2⟩))
        (min_le_min ((optimalPrice m).mono h) le_rfl)
    rw [show label f k T = poolCost T from ite_eq_right ht]
    exact (label_le _ _ _).trans ((optimalPrice m).mono h)
  step S _ o v hv := by
    have hh : poolCost (insert (applyGate o v) S) ≤ poolCost S + 1 :=
      (optimalPrice m).step S o v hv
    by_cases hs : S ⊆ cone f
    · have hu : insert (applyGate o v) S ⊆ cone f :=
        Set.insert_subset (cone_step o v (fun i => hs (hv i))) hs
      have := spare_step f (applyGate o v) S
      rw [label,label,ite_eq_left hu,ite_eq_left hs]
      omega
    rw [show label f k S = poolCost S from ite_eq_right hs]
    exact (label_le _ _ _).trans hh

def target (f : BooleanFunction m) (k : ℕ) := blend (label_local f k)

theorem target_value (f : BooleanFunction m) (k : ℕ) (S : Pool m) :
    (target f k).value S = label f k S := by
  by_cases hs : Simple S
  · exact inside _ hs
  have hu : ¬ S ⊆ cone f := fun h => hs ⟨f,h⟩
  rw [target,outside _ hs,label,ite_eq_right hu]

theorem target_self (f : BooleanFunction m) (k : ℕ) :
    (target f k).value {f} = min (complexity interpretation (single f)) k := by
  have he : ({f} : Pool m) ∩ spare f = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro g ⟨hg,hs⟩
    exact hs.2.1 hg
  have hz : poolCost (∅ : Pool m) = 0 := Nat.eq_zero_of_le_zero
    (((optimalPrice m).mono (Set.empty_subset _)).trans (optimalPrice m).free.le)
  rw [target_value,label,ite_eq_left (Set.singleton_subset_iff.mpr (cone_self f)),
    he,hz,zero_max,← optimalPrice_singleton]
  rfl

theorem target_else (f : BooleanFunction m) (k : ℕ) (hs : S ∉ face f) :
    (target f k).value S = poolCost S := by
  rw [target_value,label]
  split
  · rename_i hu
    have ht : S ⊆ spare f := by_contra fun hn => hs ⟨hu,hn⟩
    rw [Set.inter_eq_self_of_subset_left ht,max_eq_left (min_le_left _ _)]
  rfl

theorem target_low (f : BooleanFunction m) (hr : r < k) (S : Pool m) :
    (target f k).value S ≤ r ↔ poolCost S ≤ r := by
  rw [target_value,label]
  have h : poolCost (S ∩ spare f) ≤ poolCost S := (optimalPrice m).mono Set.inter_subset_left
  split <;> omega

theorem target_changes (f : BooleanFunction m) (k : ℕ) :
    differing (optimalPrice m) (target f k) ⊆ face f :=
  fun _ h => by_contra fun hs => h (target_else _ _ hs).symm

theorem target_twelve (f : BooleanFunction m) (k : ℕ) :
    (differing (optimalPrice m) (target f k)).ncard ≤ 12 :=
  (Set.ncard_le_ncard (target_changes _ _)).trans (face_le _)

theorem target_exact (h : k + 4 < complexity interpretation (single f)) :
    differing (optimalPrice m) (target f k) = face f ∧
      (differing (optimalPrice m) (target f k)).ncard = 12 := by
  have hx : (target f k).value {f} + 4 < (optimalPrice m).value {f} := by
    rw [target_self,optimalPrice_singleton]
    omega
  exact ⟨Set.Subset.antisymm (target_changes _ _) (compulsory hx),
    le_antisymm (target_twelve _ _) (twelve_lower hx)⟩

end Unary

end QGCT.Catalog
