module

public import QGCT.BooleanSemantics.Coefficients

/-!
# Low layers of a function on a finite cube

Agreement through Hamming weight `d` is equivalent to agreement of the multilinear
extensions through degree `d`. At the first differing input, the difference itself
is the difference of the corresponding squarefree coefficients.

For a nonempty uniform family of proper subsets, taking its upward closure preserves
all layers through the common size and changes the very next layer.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset MvPolynomial
open Cslib.BitString (bitPoint bitVal multilinearExtension multilinearExtension_mem_restrictDegree
  eval_multilinearExtension)

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The one positions of a bit string. -/
def ones (x : ι → Bool) : Finset ι := univ.filter fun i => x i = true

omit [DecidableEq ι] in
@[simp] theorem mem_ones {x : ι → Bool} {i : ι} : i ∈ ones x ↔ x i = true := by
  simp [ones]

@[simp] theorem ones_bits (S : Finset ι) : ones (bits S) = S := by
  ext i
  simp [bits]

@[simp] theorem bits_ones (x : ι → Bool) : bits (ones x) = x := by
  funext i
  simp [bits]

/-- Exact locality of the semantic low layers. -/
theorem agreement_iff_components (f g : (ι → Bool) → R) (d : ℕ) :
    (∀ x, (ones x).card ≤ d → f x = g x) ↔
    (∀ n ≤ d, homogeneousComponent n (multilinearExtension f) =
      homogeneousComponent n (multilinearExtension g)) := by
  have h := eval_bits_iff_components (multilinearExtension f) (multilinearExtension g) d
  simp only [eval_multilinearExtension,
    multilinearize_eq_self (multilinearExtension_mem_restrictDegree _)] at h
  rw [← h]
  exact ⟨fun he S hs => he _ (by simpa using hs),
    fun he x hx => by simpa using he (ones x) hx⟩

/-- At a support on which two tables first differ, the difference of the two
canonical coefficients is exactly the difference of the observed values. -/
theorem coeff_sub_at_boundary (f g : (ι → Bool) → R) (S : Finset ι)
    (h : ∀ T ⊂ S, f (bits T) = g (bits T)) :
    (multilinearExtension f).coeff (squarefreeExp S) -
      (multilinearExtension g).coeff (squarefreeExp S) = f (bits S) - g (bits S) := by
  have hiff := eval_bits_iff_coeff_of_downset (multilinearExtension f)
    (multilinearExtension g) (fun T => T ⊂ S) (fun hsub hs =>
      ⟨hsub.trans hs.1, fun hst => hs.2 (hst.trans hsub)⟩)
  simp only [eval_multilinearExtension,
    multilinearize_eq_self (multilinearExtension_mem_restrictDegree _)] at hiff
  have he (u : (ι → Bool) → R) :
      u (bits S) = (∑ T ∈ S.powerset.erase S, (multilinearExtension u).coeff (squarefreeExp T))
        + (multilinearExtension u).coeff (squarefreeExp S) := by
    rw [sum_erase_add _ _ (mem_powerset.mpr Subset.rfl)]
    simpa only [eval_multilinearExtension,
      multilinearize_eq_self (multilinearExtension_mem_restrictDegree _)] using
      eval_bits_eq_sum (multilinearExtension u) S
  have heq : ∑ T ∈ S.powerset.erase S, (multilinearExtension f).coeff (squarefreeExp T) =
      ∑ T ∈ S.powerset.erase S, (multilinearExtension g).coeff (squarefreeExp T) := by
    refine sum_congr rfl fun T ht => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp ht
    exact hiff.mp h T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hmem, hne⟩)
  rw [he f, he g, heq, add_sub_add_left_eq_sub]

/-- If a table is zero strictly below a given weight, the coefficient at that
weight is its value on the indicated support. -/
theorem coeff_at_minimum_weight (f : (ι → Bool) → R) (x : ι → Bool)
    (h : ∀ y, (ones y).card < (ones x).card → f y = 0) :
    (multilinearExtension f).coeff (squarefreeExp (ones x)) = f x := by
  have hz : multilinearExtension (fun _ : ι → Bool => (0 : R)) = 0 := by
    simp [multilinearExtension]
  have he := coeff_sub_at_boundary f (fun _ => 0) (ones x) (fun T hT =>
    h (bits T) (by simpa using card_lt_card hT))
  simpa [hz] using he

/-- The extension of a table vanishing through weight `d` vanishes through degree `d`. -/
theorem component_eq_zero_of_vanishes (f : (ι → Bool) → R) (d : ℕ)
    (h : ∀ x, (ones x).card ≤ d → f x = 0) :
    homogeneousComponent d (multilinearExtension f) = 0 := by
  have he := (agreement_iff_components f (fun _ => 0) d).mp h d le_rfl
  simpa [multilinearExtension] using he

/-- All accepted strings in a uniform family have one common weight. -/
def Uniform (f : (ι → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ x, f x = true → (ones x).card = d

open Classical in
/-- Accept an input if it contains an accepted string as a subset. -/
def upward (f : (ι → Bool) → Bool) (x : ι → Bool) : Bool :=
  decide (∃ y, f y = true ∧ ones y ⊆ ones x)

theorem upward_iff {f : (ι → Bool) → Bool} {x : ι → Bool} :
    upward f x = true ↔ ∃ y, f y = true ∧ ones y ⊆ ones x := by
  simp [upward]

variable {f : (ι → Bool) → Bool} {d : ℕ}

theorem Uniform.upward_eq (hf : Uniform f d) (x : ι → Bool) (hx : (ones x).card ≤ d) :
    upward f x = f x := by
  rw [Bool.eq_iff_iff, upward_iff]
  constructor
  · rintro ⟨y, hy, hsub⟩
    have he := eq_of_subset_of_card_le hsub (hx.trans (hf y hy).ge)
    have hyx : y = x := by simpa using congrArg bits he
    exact hyx ▸ hy
  · exact fun h => ⟨x, h, Subset.rfl⟩

theorem Uniform.upward_components (R : Type*) [CommRing R] (hf : Uniform f d) :
    ∀ n ≤ d, homogeneousComponent n (multilinearExtension fun x => bitVal R (upward f x)) =
      homogeneousComponent n (multilinearExtension fun x => bitVal R (f x)) :=
  (agreement_iff_components _ _ d).mp fun x hx => congrArg (bitVal R) (hf.upward_eq x hx)

theorem Uniform.component_below (R : Type*) [CommRing R] (hf : Uniform f d)
    {n : ℕ} (hn : n < d) :
    homogeneousComponent n (multilinearExtension fun x => bitVal R (f x)) = 0 := by
  apply component_eq_zero_of_vanishes
  intro x hx
  have hx' : f x = false := Bool.eq_false_iff.mpr fun h => (hx.trans_lt hn).ne (hf x h)
  simp [hx']

/-- On the next layer, the discrepancy at a support is one precisely if it
contains a witness. This formula holds in every characteristic. -/
theorem Uniform.upward_coeff_succ (R : Type*) [CommRing R] (hf : Uniform f d)
    (S : Finset ι) (hS : S.card = d + 1) :
    (multilinearExtension fun x => bitVal R (upward f x)).coeff (squarefreeExp S) -
      (multilinearExtension fun x => bitVal R (f x)).coeff (squarefreeExp S) =
        bitVal R (upward f (bits S)) := by
  have hno : f (bits S) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := hf (bits S) h
    rw [ones_bits, hS] at this
    omega
  rw [coeff_sub_at_boundary _ _ S, hno]
  · simp
  · intro T hT
    exact congrArg (bitVal R) (hf.upward_eq (bits T) (by
      rw [ones_bits]
      have := card_lt_card hT
      omega))

/-- The common size is the *last* degree through which the two extensions agree,
provided there is a witness and at least one additional coordinate. -/
theorem Uniform.upward_component_succ_ne (R : Type*) [CommRing R] [Nontrivial R]
    (hf : Uniform f d) (hex : ∃ x, f x = true) (hd : d < Fintype.card ι) :
    homogeneousComponent (d + 1) (multilinearExtension fun x => bitVal R (upward f x)) ≠
      homogeneousComponent (d + 1) (multilinearExtension fun x => bitVal R (f x)) := by
  obtain ⟨x, hx⟩ := hex
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (ones x).card < (univ : Finset ι).card by rw [hf x hx, card_univ]; exact hd)
  let S := insert i (ones x)
  have hS : S.card = d + 1 := by simp [S, hi, hf x hx]
  have hup : upward f (bits S) = true :=
    upward_iff.mpr ⟨x, hx, by rw [ones_bits]; exact subset_insert _ _⟩
  intro he
  have hc := congrArg (fun p : MvPolynomial ι R => p.coeff (squarefreeExp S)) he
  simp only [coeff_homogeneousComponent, degree_squarefreeExp, hS, ite_true] at hc
  have hdif := hf.upward_coeff_succ R S hS
  rw [hc, sub_self, hup] at hdif
  exact zero_ne_one hdif

end QGCT.BooleanSemantics
