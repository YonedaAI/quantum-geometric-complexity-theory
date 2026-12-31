module

public import QGCT.Catalog.UnaryProfiles

/-!
# Full threshold width and exact agreement on operational pools

Every legal singleton assignment can coexist with true gate prices on
all pools containing all inputs. Such a price has at least the true
width at every layer. The one-wire construction also attains exactly
the true optimal global width.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse Tail

variable {S : Pool m} {h : Pool m → ℕ} {b R : ℕ}

theorem Simple.small (hs : Simple S) : poolCost S ≤ Sparse.budget m + 3 := by
  rcases S.eq_empty_or_nonempty with he|hn
  · subst S
    exact (((optimalPrice m).mono (Set.empty_subset _)).trans
      (optimalPrice m).free.le).trans (Nat.zero_le _)
  have hh : height S ≤ Sparse.budget m := height_le (fun _ _ => Sparse.charge _)
  exact (hs.cost hn).trans (Nat.add_le_add hh (by have := hs.size; omega))

/-- Original threshold labels, with no offset. -/
theorem high (a : Local h) (hr : Sparse.budget m + 3 ≤ r) (S : Pool m) :
    (blend a).value S ≤ r ↔ poolCost S ≤ r := by
  refine ⟨fun hp => ?_,fun hc => (greatest_price S _).trans hc⟩
  by_cases hs : Simple S
  · exact hs.small.trans hr
  rwa [outside _ hs] at hp

theorem obligatory {p : Price m} (ho : ∀ S, inputs m ⊆ S → p.value S = poolCost S)
    (ha : AtMost p r b) : AtMost (optimalPrice m) r b := by
  obtain ⟨T,hT⟩ := ha
  let U (i : Fin (2^b)) : Pool m := if inputs m ⊆ T i then T i else ∅
  have hu (i) : poolCost (U i) ≤ r := by
    unfold U
    split
    · rename_i hx
      rw [← ho _ hx]
      exact (hT _).mpr ⟨i,Set.Subset.rfl⟩
    exact (((optimalPrice m).mono (Set.empty_subset _)).trans
      (optimalPrice m).free.le).trans (Nat.zero_le _)
  refine ⟨U,fun S => ⟨fun hs => ?_,?_⟩⟩
  · have hc : p.value (S ∪ inputs m) ≤ r := by
      rw [ho _ Set.subset_union_right,cost_inputs]
      exact hs
    obtain ⟨i,hi⟩ := (hT _).mp hc
    refine ⟨i,?_⟩
    rw [show U i = T i from ite_eq_left (Set.subset_union_right.trans hi)]
    exact Set.subset_union_left.trans hi
  rintro ⟨i,hi⟩
  exact ((optimalPrice m).mono hi).trans (hu i)

theorem width_lower (hm : 2 ≤ m) (a : Local h) (hw : Fits (blend a) R b) :
    menuWidth m R ≤ b :=
  (optimal_fits m R b).mp (fun i => obligatory (fun _ hS => unchanged hm a hS) (hw i))

theorem width_exact (hm : 14 ≤ m) (a : Local h) (hr : 2^(2^m)-m ≤ R) :
    Fits (blend a) R b ↔ menuWidth m R ≤ b := by
  refine ⟨width_lower (by omega) a,fun hw i => ?_⟩
  have ht := below_width hm hr
  have hh := affordable hm
  have hb := margin hm
  have := Nat.lt_two_pow_self (n := m)
  by_cases hi : i.val < Sparse.budget m + 3
  · apply low_fits hm _ (by omega)
    intro S hS
    by_cases hs : Simple S
    · exact hs.size.trans (by omega)
    rw [outside _ hs] at hS
    have := pool_card_le S
    omega
  exact (at_most_congr (p := blend a) (q := optimalPrice m)
    (k := i.val) (high a (by omega))).mpr ((optimal_fits m R b).mpr hw i)

/-- Exact program data, all high thresholds and all full widths can be
retained simultaneously with any admissible singleton profile. -/
theorem extend_profile (hm : 14 ≤ m) {v : BooleanFunction m → ℕ} (a : Admissible v) :
    ∃ p : Price m, (∀ f, p.value {f} = v f) ∧
      (∀ S, inputs m ⊆ S → p.value S = poolCost S) ∧
      (∀ r, Sparse.budget m + 3 ≤ r → ∀ S, p.value S ≤ r ↔ poolCost S ≤ r) ∧
      (∀ R b, 2^(2^m)-m ≤ R → (Fits p R b ↔ menuWidth m R ≤ b)) := by
  exact ⟨realize a,realize_value a,fun _ hs => unchanged (by omega) _ hs,
    fun _ hr => high _ hr,fun _ _ hr => width_exact hm _ hr⟩

end Unary

end QGCT.Catalog
