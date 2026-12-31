module

public import QGCT.Masking.PairTensor

/-!
# Stable certificates from sparse entries of the second tensor

Use the positive nonzero displacements of whichever color is less
frequent. At fixed weight, a candidate with no drop of eight or more
on this set has the same entire second tensor. The probes are allowed
to depend on the specified target table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity QGCT.Moments QGCT.Batch

variable {n : ℕ} {f g : BooleanFunction n}

def minority (f : BooleanFunction n) : BooleanFunction n :=
  if Phase.count f ≤ 2^n - Phase.count f then f else complement f

theorem minority_count (f : BooleanFunction n) :
    Phase.count (minority f) = min (Phase.count f) (2^n - Phase.count f) := by
  rw [minority]
  split
  · exact (min_eq_left ‹_›).symm
  rw [complement_count,min_eq_right (by omega)]

def pairQueries (f : BooleanFunction n) := differences (minority f)

theorem pairQueries_card (f : BooleanFunction n) :
    (pairQueries f).card ≤ (min (Phase.count f) (2^n - Phase.count f)).choose 2 := by
  rw [← minority_count]
  exact differences_card _

theorem pairMeasurement_minor (f : BooleanFunction n) (v : BitString n) :
    pairMeasurement (minority f) v = pairMeasurement f v := by
  rw [minority]
  split
  · rfl
  have he (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
  simp [pairMeasurement,moment,Fin.prod_univ_two,complement,he]

theorem pairCount_eq_of_sparse (hw : Phase.count f = Phase.count g)
    (h : ∀ v ∈ differences f, pairMeasurement f v < pairMeasurement g v + 8) :
    ∀ v, pairCount f v = pairCount g v := by
  have hle (v : BitString n) : pairCount f v ≤ pairCount g v := by
    by_cases hv : v = origin n
    · simp [hv,hw]
    by_cases hp : 0 < pairCount f v
    · have he := h v ((mem_differences _ _).mpr ⟨hv,hp⟩)
      rw [pairMeasurement_eq,pairMeasurement_eq,hw] at he
      have hs : (pairCount f v : ℝ) < (pairCount g v : ℝ) + 2 := by linarith
      have hh : pairCount f v < pairCount g v + 2 := by exact_mod_cast hs
      obtain ⟨i,hi⟩ := pairCount_even f hv
      obtain ⟨j,hj⟩ := pairCount_even g hv
      omega
    omega
  have ha := (sum_eq_sum_iff_of_le (s := univ) (fun v _ => hle v)).mp
    (by rw [pairCount_sum,pairCount_sum,hw])
  exact fun v => ha v (mem_univ v)

def ClosePairs (f g : BooleanFunction n) : Prop :=
  ∀ v ∈ pairQueries f, pairMeasurement f v < pairMeasurement g v + 8

theorem ClosePairs.agreement (h : ClosePairs f g) (hw : Phase.count f = Phase.count g) :
    Agreement f g 2 := by
  have he := pairCount_eq_of_sparse (f := minority f) (g := minority g)
    (by rw [minority_count,minority_count,hw]) (by
      intro v hv
      rw [pairMeasurement_minor,pairMeasurement_minor]
      exact h v hv)
  apply agreement_of_pairCount
  intro v
  have hm : pairMeasurement (minority f) v = pairMeasurement (minority g) v :=
    agreement_of_pairCount he _ le_rfl _
  rw [pairMeasurement_minor,pairMeasurement_minor,pairMeasurement_eq,pairMeasurement_eq,hw] at hm
  exact Nat.cast_injective (R := ℝ) (by linarith only [hm])

theorem closePairs_iff (hw : Phase.count f = Phase.count g) :
    ClosePairs f g ↔ Agreement f g 2 := by
  refine ⟨fun h => h.agreement hw, fun h v _ => ?_⟩
  rw [pairMeasurement,pairMeasurement,h 2 le_rfl]
  linarith

theorem sparse_translation_iff (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g) :
    ClosePairs f g ↔ IsTranslate f g := by
  rw [closePairs_iff hw,← pairCount_iff_translation ho]
  exact ⟨Agreement.pairCount_eq,agreement_of_pairCount⟩

theorem sparse_stability (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g)
    (A : BitString n → ℝ) (h : ∀ v ∈ pairQueries f,
      |A v - pairMeasurement f v| < 4 ∧ |A v - pairMeasurement g v| < 4) :
    IsTranslate f g := by
  apply (sparse_translation_iff ho hw).mp
  intro v hv
  obtain ⟨hf,hg⟩ := h v hv
  linarith only [(abs_lt.mp hf).1,(abs_lt.mp hg).2]

theorem sparse_complexity_gap (ho : Odd (Phase.count f)) (hw : Phase.count f = Phase.count g)
    (hc : size g + n < size f ∨ maximumPrice {g} + n < maximumPrice {f}) :
    ∃ v ∈ pairQueries f, pairMeasurement g v + 8 ≤ pairMeasurement f v := by
  by_contra! h
  have ht := (sparse_translation_iff ho hw).mp h
  exact hc.elim ht.size_le.not_gt ht.price_le.not_gt

/-- At the closed error radius four even simultaneous measurements at
every displacement can fail to determine an odd-weight orbit. -/
theorem sparse_radius_sharp :
    ∃ (f g : BooleanFunction 3) (A : BitString 3 → ℝ),
      Phase.count f = 3 ∧ Phase.count g = 3 ∧ ¬ IsTranslate f g ∧
      ∀ v, |A v - pairMeasurement f v| ≤ 4 ∧ |A v - pairMeasurement g v| ≤ 4 := by
  obtain ⟨f,g,hf,hg,_,hn⟩ :=
    (fixed_count_collision_iff (d := 1) (by decide) 3 3).mpr (by unfold CountRange; decide)
  let A : BitString 3 → ℝ := fun v => if v = origin 3 then 8 else 0
  have he (u : BooleanFunction 3) (hu : Phase.count u = 3) (v : BitString 3) :
      |A v - pairMeasurement u v| ≤ 4 := by
    rw [pairMeasurement_eq,hu]
    by_cases hv : v = origin 3
    · norm_num [A,hv,hu]
    obtain ⟨i,hi⟩ := pairCount_even u hv
    have hl := pairCount_le u v
    rcases (show pairCount u v = 0 ∨ pairCount u v = 2 by omega) with h|h <;> norm_num [A,hv,h]
  exact ⟨f,g,A,hf,hg,hn,fun v => ⟨he _ hf v,he _ hg v⟩⟩

end QGCT.Masking
