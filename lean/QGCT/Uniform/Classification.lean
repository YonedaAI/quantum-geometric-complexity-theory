module

public import QGCT.Uniform.Essential
public import QGCT.Uniform.Universal

/-!
# One unitary classifies polynomial time among decidable projections

This is a uniform P criterion on words, with no circuit lower bound as
an intermediate hypothesis. The universal unitary is existential. Its
construction does not exhibit an NP projection with positive essential
norm. The deterministic time hierarchy does give such an EXP projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter Turing.MultiTapeTM

namespace QGCT.Uniform.Universal

variable (U : Universal) {A : Set Word}

def defect (A : Set Word) := (detect A).commutator U.pair

theorem finite_rows (ha : A ∈ P encBits) :
    ∀ᶠ x in cofinite, ∀ v, U.defect A v x = 0 := by
  classical
  have h := (swap_cofinite_iff U.pair (P := (· ∈ A))).mpr (U.quiet A ha)
  filter_upwards [h] with x hx
  intro v
  rw [defect,Reading.at_word]
  simp [detect_value,hx]

theorem compact (ha : A ∈ P encBits) : IsCompactOperator (U.defect A) :=
  finite_rows_compact _ (U.finite_rows ha)

theorem unit_distance (hd : IsDecidable A encBits) (hn : A ∉ P encBits) :
    essential (U.defect A) = 1 := by
  classical
  refine le_antisymm ((essential_le_norm _).trans ((detect A).commutator_norm U.pair))
    (le_of_not_gt fun h => ?_)
  obtain ⟨n,⟨hx,hy⟩,hh⟩ := ((U.loud A hd hn).often.and_eventually
    ((detect A).pairs_of_essential_lt U.pair h)).exists
  simp [detect_value,hx,hy] at hh

theorem classification (hd : IsDecidable A encBits) :
    A ∈ P encBits ↔ IsCompactOperator (U.defect A) := by
  refine ⟨U.compact,fun h => ?_⟩
  by_contra hn
  exact one_ne_zero ((U.unit_distance hd hn).symm.trans ((compact_iff _).mp h))

theorem classification_norm (hd : IsDecidable A encBits) :
    A ∉ P encBits ↔ essential (U.defect A) = 1 := by
  refine ⟨U.unit_distance hd,fun h ha => ?_⟩
  exact zero_ne_one (((compact_iff _).mp (U.compact ha)).symm.trans h)

theorem gap_to_compact (hd : IsDecidable A encBits) (hn : A ∉ P encBits)
    {K : Operator} (hk : IsCompactOperator K) : 1 ≤ ‖U.defect A - K‖ := by
  rw [← U.unit_distance hd hn,← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (show K ∈ compactSet from hk)

theorem separation_compact :
    P encBits ≠ NP encBits ↔
      ∃ D : Description, ¬ IsCompactOperator (U.defect D.language) := by
  rw [U.separation_iff]
  exact exists_congr fun D => (U.split_iff (decidable_np D.in_NP)).symm.trans
    (not_congr (U.classification (decidable_np D.in_NP)))

theorem separation_norm :
    P encBits ≠ NP encBits ↔
      ∃ D : Description, essential (U.defect D.language) = 1 := by
  rw [U.separation_iff]
  exact exists_congr fun D => (U.split_iff (decidable_np D.in_NP)).symm.trans
    (U.classification_norm (decidable_np D.in_NP))

theorem exponential_norm :
    ∃ A ∈ EXP encBits, essential (U.defect A) = 1 := by
  obtain ⟨A,ha,hb⟩ := U.exponential_control
  have hd := isDecidable_of_mem_EXP ha
  exact ⟨A,ha,U.unit_distance hd ((U.split_iff hd).mpr hb)⟩

end QGCT.Uniform.Universal
