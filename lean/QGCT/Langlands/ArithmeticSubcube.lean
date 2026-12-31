module

public import QGCT.Langlands.ArithmeticOmission

/-!
# Sharp sparse recovery and minimum distance at every input width

Two parity classes restricted to a subcube provide a collision with
exactly the minimum possible distance. Their twists differ precisely
when the marked set contains every free coordinate of the subcube.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A parity class on the subcube in which the coordinates outside
`S` are fixed at zero. -/
def cubeParity (S : Finset L) (b : Bool) (x : L → Bool) : Bool :=
  if subsetBits.symm x ⊆ S then signedParity S b x else false

private theorem powerset_as_filter (S : Finset L) :
    S.powerset = univ.filter (fun U : Finset L => U ⊆ S) := by ext; simp

theorem cubeParity_distance (S : Finset L) :
    tableDistance (cubeParity S false) (cubeParity S true) = 2 ^ S.card := by
  rw [tableDistance, ← card_powerset, powerset_as_filter, card_filter, card_filter]
  refine Fintype.sum_equiv subsetBits.symm _ _ ?_
  intro x
  by_cases hx : subsetBits.symm x ⊆ S <;> simp [cubeParity, hx, signedParity]

theorem cubeParity_ne (S : Finset L) : cubeParity S false ≠ cubeParity S true := by
  intro he
  have hh := cubeParity_distance S
  rw [he] at hh
  simp [tableDistance] at hh
  exact (by positivity : 0 < 2 ^ S.card).ne hh

theorem cubeParity_excess (S : Finset L) (b : Bool) :
    excess (cubeParity S b) (cubeParity S (!b)) = univ.filter fun x => cubeParity S b x = true := by
  ext x
  by_cases hx : subsetBits.symm x ⊆ S <;> cases b <;> simp [excess, cubeParity, hx, signedParity]

/-- The Fourier difference is supported exactly on the supersets of `S`. -/
theorem cubeParity_difference (S T : Finset L) :
    inputMoment (cubeParity S false) T - inputMoment (cubeParity S true) T =
      if S ⊆ T then (2 : ℂ) ^ (S.card + 1) else 0 := by
  calc
    _ = ∑ U ∈ S.powerset, 2 * (walsh (subsetBits S) U * walsh (subsetBits T) U) := by
      rw [inputMoment, inputMoment, ← sum_sub_distrib, powerset_as_filter, sum_filter]
      refine Fintype.sum_equiv subsetBits.symm _ _ ?_
      intro x
      obtain ⟨U,rfl⟩ := subsetBits.surjective x
      simp only [cubeParity, Equiv.symm_apply_apply]
      by_cases hu : U ⊆ S
      · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left hu, phaseSign_signedParity,
          phaseSign_signedParity, walsh_subsetBits U S, walsh_subsetBits U T]
        simp [phaseSign]
        ring
      · simp [hu]
    _ = _ := by
      have hc : (∀ i ∈ S, subsetBits S i = subsetBits T i) ↔ S ⊆ T := by
        simp only [subsetBits, Equiv.coe_fn_mk]
        constructor
        · intro he i hi
          simpa [hi] using he i hi
        · intro h i hi
          simp [hi, h hi]
      rw [← mul_sum, walsh_orthogonality, pow_succ]
      by_cases h : S ⊆ T <;> simp [hc, h, mul_comm]

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem cubeParity_inputL_eq_iff (S T : Finset L) :
    inputL h s (cubeParity S false) T = inputL h t (cubeParity S true) T ↔ ¬ S ⊆ T := by
  rw [inputL_eq_iff_moment, ← sub_eq_zero, cubeParity_difference]
  split <;> simp_all

theorem cubeParity_agreement_iff (S : Finset L) (d : ℕ) :
    InputAgreement h s t (cubeParity S false) (cubeParity S true) d ↔ d < S.card := by
  simp only [InputAgreement, cubeParity_inputL_eq_iff]
  exact ⟨fun hh => lt_of_not_ge fun hs => hh S hs (by rfl),
    fun hd T ht hst => hd.not_ge ((card_le_card hst).trans ht)⟩

theorem cubeParity_sparse (S : Finset L) {d : ℕ} (hs : S.card = d + 1) :
    #{x | cubeParity S false x = true} = 2 ^ d ∧ #{x | cubeParity S true x = true} = 2 ^ d := by
  have hn : ¬ S ⊆ ∅ := fun he => by have := card_le_card he; simp [hs] at this
  have he := cubeParity_difference S ∅
  rw [inputMoment_sub, ite_eq_right hn, mul_eq_zero, or_iff_right (by norm_num), sub_eq_zero] at he
  simp [walshMoment, walsh] at he
  have hd := cubeParity_distance S
  rw [hs, pow_succ, tableDistance_eq] at hd
  rw [← cubeParity_excess, ← cubeParity_excess]
  simp only [Bool.not_false, Bool.not_true]
  omega

/-- Sharp simultaneous attainment of the sparsity and Hamming bounds. -/
theorem exists_sharp_input_collision (L : Type*) [Fintype L] [DecidableEq L] {d : ℕ}
    (hd : d < Fintype.card L) :
    ∃ f g : (L → Bool) → Bool, f ≠ g ∧ InputAgreement h s t f g d ∧
      #{x | f x = true} = 2 ^ d ∧ #{x | g x = true} = 2 ^ d ∧ tableDistance f g = 2 ^ (d+1) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset L))
    (n := d+1) (by rw [card_univ]; omega)
  obtain ⟨hf,hg⟩ := cubeParity_sparse S hs
  exact ⟨_,_,cubeParity_ne S,(cubeParity_agreement_iff h s t S d).mpr (by omega), hf, hg,
    (cubeParity_distance S).trans (by rw [hs])⟩

/-- Exact threshold for identification of sparsely accepting predicates
against arbitrary competitors. -/
theorem universal_sparse_input_iff (L : Type*) [Fintype L] [DecidableEq L] (d b : ℕ) :
    (∀ f g : (L → Bool) → Bool, #{x | f x = true} < b → InputAgreement h s t f g d → f = g) ↔
      Fintype.card L ≤ d ∨ b ≤ 2 ^ d := by
  constructor
  · intro hh
    by_contra! hn
    obtain ⟨f,g,hne,hfg,hf,_⟩ := exists_sharp_input_collision h s t L hn.1
    exact hne (hh f g (hf.trans_lt hn.2) hfg)
  · rintro (hd|hb) f g hf hfg
    · exact (inputAgreement_iff_eq_of_full h s t f g d hd).mp hfg
    · exact hfg.eq_of_sparse h s t (hf.trans_le hb)

end QGCT.Langlands.Arithmetic
