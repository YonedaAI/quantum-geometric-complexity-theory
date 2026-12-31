module

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coefficients in the Boolean quotient

A monomial on the cube depends only on its support. Summing its coefficients over
each support gives a canonical representative, even for infinitely many variables.
Agreement on the Hamming ball around zero through radius `d` is equivalent to equality
of the homogeneous components through degree `d` of these representatives.

The ideal and the uniqueness of multilinear representatives come from
`CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient`.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Finset MvPolynomial
open Cslib.BitString (bitVal bitPoint bitVal_pow boolIdeal mem_boolIdeal_iff_forall_eval_bitPoint
  eq_of_mem_restrictDegree_of_forall_eval_bitPoint multilinearExtension
  multilinearExtension_mem_restrictDegree eval_multilinearExtension)

variable {ι R : Type*} [CommRing R]

/-- The squarefree exponent vector of a finite set of variables. -/
def squarefreeExp (S : Finset ι) : ι →₀ ℕ :=
  Finsupp.indicator S fun _ _ => 1

theorem squarefreeExp_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    squarefreeExp S i = if i ∈ S then 1 else 0 := by
  simp [squarefreeExp, Finsupp.indicator_apply]

@[simp] theorem support_squarefreeExp (S : Finset ι) : (squarefreeExp S).support = S := by
  classical
  ext i
  simp [Finsupp.mem_support_iff, squarefreeExp_apply]

@[simp] theorem degree_squarefreeExp (S : Finset ι) : (squarefreeExp S).degree = S.card := by
  classical
  rw [Finsupp.degree_apply, support_squarefreeExp]
  exact (sum_congr rfl fun i hi => (squarefreeExp_apply S i).trans (ite_eq_left hi)).trans (by simp)

theorem squarefreeExp_injective : Function.Injective (squarefreeExp (ι := ι)) :=
  Function.LeftInverse.injective (g := Finsupp.support) support_squarefreeExp

theorem eq_squarefreeExp_of_le_one {m : ι →₀ ℕ} (h : ∀ i, m i ≤ 1) :
    m = squarefreeExp m.support := by
  classical
  ext i
  simp only [squarefreeExp_apply, Finsupp.mem_support_iff]
  have := h i
  split <;> omega

theorem support_card_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [Finsupp.degree_apply]
  calc
    _ = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun _ hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

/-- Collapse positive exponents to one and combine like monomials. -/
def multilinearize (p : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ p.support, monomial (squarefreeExp m.support) (p.coeff m)

theorem multilinearize_mem (p : MvPolynomial ι R) :
    multilinearize p ∈ restrictDegree ι R 1 := by
  classical
  refine Submodule.sum_mem _ fun m _ => (mem_restrictDegree _ _ _).mpr ?_
  intro t ht i
  obtain rfl := mem_singleton.mp (support_monomial_subset ht)
  rw [squarefreeExp_apply]
  split <;> simp

theorem eval_bitPoint_monomial (m : ι →₀ ℕ) (a : R) (x : ι → Bool) :
    eval (bitPoint x) (monomial m a) = a * ∏ i ∈ m.support, bitVal R (x i) := by
  rw [eval_monomial, Finsupp.prod]
  exact congrArg (a * ·) (prod_congr rfl fun i hi =>
    bitVal_pow (x i) (Finsupp.mem_support_iff.mp hi))

@[simp] theorem eval_multilinearize (p : MvPolynomial ι R) (x : ι → Bool) :
    eval (bitPoint x) (multilinearize p) = eval (bitPoint x) p := by
  unfold multilinearize
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_bitPoint_monomial, support_squarefreeExp]

theorem totalDegree_multilinearize_le (p : MvPolynomial ι R) :
    (multilinearize p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro m hm
  exact (isHomogeneous_monomial _ (degree_squarefreeExp m.support)).totalDegree_le.trans
    ((support_card_le_degree m).trans (le_totalDegree hm))

theorem multilinearize_eq_self {p : MvPolynomial ι R} (hp : p ∈ restrictDegree ι R 1) :
    multilinearize p = p :=
  eq_of_mem_restrictDegree_of_forall_eval_bitPoint (multilinearize_mem _) hp
    (eval_multilinearize p)

theorem multilinearize_eq_extension [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι R) :
    multilinearize p = multilinearExtension (fun x => eval (bitPoint x) p) :=
  eq_of_mem_restrictDegree_of_forall_eval_bitPoint (multilinearize_mem _)
    (multilinearExtension_mem_restrictDegree _) fun x =>
      (eval_multilinearize p x).trans (eval_multilinearExtension (fun y => eval (bitPoint y) p) x).symm

theorem sub_mem_boolIdeal_iff {p q : MvPolynomial ι R} :
    p - q ∈ boolIdeal ι R ↔ multilinearize p = multilinearize q := by
  simp only [mem_boolIdeal_iff_forall_eval_bitPoint, map_sub, sub_eq_zero]
  constructor
  · intro h
    exact eq_of_mem_restrictDegree_of_forall_eval_bitPoint (multilinearize_mem _)
      (multilinearize_mem _) fun x => by rw [eval_multilinearize, eval_multilinearize, h]
  · intro h x
    rw [← eval_multilinearize p, h, eval_multilinearize]

/-- The coefficient indexed by `S` sums precisely the formal coefficients with that support. -/
theorem coeff_multilinearize [DecidableEq ι] (p : MvPolynomial ι R) (S : Finset ι) :
    (multilinearize p).coeff (squarefreeExp S) =
      ∑ m ∈ p.support with m.support = S, p.coeff m := by
  simp only [multilinearize, coeff_sum, coeff_monomial, squarefreeExp_injective.eq_iff,
    sum_filter, eq_comm]


/-- The Boolean input with ones exactly on `S`. -/
def bits [DecidableEq ι] (S : Finset ι) (i : ι) : Bool := decide (i ∈ S)

theorem eval_bits_monomial [DecidableEq ι] (m : ι →₀ ℕ) (a : R) (S : Finset ι) :
    eval (bitPoint (bits S)) (monomial m a) = if m.support ⊆ S then a else 0 := by
  rw [eval_bitPoint_monomial]
  split_ifs with h
  · rw [prod_eq_one fun i hi => by simp [bits, h hi], mul_one]
  · obtain ⟨i, hi, hiS⟩ := not_subset.mp h
    rw [prod_eq_zero hi (by simp [bits, hiS]), mul_zero]

/-- The Boolean table is the subset sum of the canonical coefficients. -/
theorem eval_bits_eq_sum [DecidableEq ι] (p : MvPolynomial ι R) (S : Finset ι) :
    eval (bitPoint (bits S)) p =
      ∑ T ∈ S.powerset, (multilinearize p).coeff (squarefreeExp T) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [eval_bits_monomial, coeff_multilinearize, sum_filter]
  rw [sum_comm (s := S.powerset) (t := p.support)]
  exact sum_congr rfl fun m _ => by simp [mem_powerset]

/-- On any down-set of supports, cube evaluations and canonical coefficients contain
precisely the same information. -/
theorem eval_bits_iff_coeff_of_downset [DecidableEq ι]
    (p q : MvPolynomial ι R) (P : Finset ι → Prop)
    (hP : ∀ {S T}, T ⊆ S → P S → P T) :
    (∀ S, P S → eval (bitPoint (bits S)) p = eval (bitPoint (bits S)) q) ↔
    (∀ S, P S → (multilinearize p).coeff (squarefreeExp S) =
      (multilinearize q).coeff (squarefreeExp S)) := by
  simp only [eval_bits_eq_sum]
  constructor
  · intro h S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hs
      have hh := h S hs
      have hm : S ∈ S.powerset := mem_powerset.mpr Subset.rfl
      rw [← sum_erase_add _ _ hm, ← sum_erase_add _ (fun T =>
        (multilinearize q).coeff (squarefreeExp T)) hm] at hh
      have heq : ∑ T ∈ S.powerset.erase S, (multilinearize p).coeff (squarefreeExp T) =
          ∑ T ∈ S.powerset.erase S, (multilinearize q).coeff (squarefreeExp T) := by
        refine sum_congr rfl fun T ht => ?_
        obtain ⟨hne, hmem⟩ := mem_erase.mp ht
        have hsub := mem_powerset.mp hmem
        exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (hP hsub hs)
      rw [heq] at hh
      exact add_left_cancel hh
  · intro h S hs
    exact sum_congr rfl fun T ht => h T (hP (mem_powerset.mp ht) hs)

/-- A single semantic layer is determined by grouped coefficients at its support size. -/
theorem component_multilinearize_eq_iff (p q : MvPolynomial ι R) (d : ℕ) :
    homogeneousComponent d (multilinearize p) = homogeneousComponent d (multilinearize q) ↔
    ∀ S : Finset ι, S.card = d → (multilinearize p).coeff (squarefreeExp S) =
      (multilinearize q).coeff (squarefreeExp S) := by
  constructor
  · intro h S hS
    simpa only [coeff_homogeneousComponent, degree_squarefreeExp, hS, ite_true] using
      congrArg (fun r : MvPolynomial ι R => r.coeff (squarefreeExp S)) h
  · intro h
    ext m
    simp only [coeff_homogeneousComponent]
    split_ifs with hd
    · by_cases hm : ∀ i, m i ≤ 1
      · have heq := eq_squarefreeExp_of_le_one hm
        have hc : m.support.card = d := (degree_squarefreeExp _).symm.trans
          ((congrArg Finsupp.degree heq.symm).trans hd)
        exact heq.symm ▸ h m.support hc
      · have hz (r : MvPolynomial ι R) : (multilinearize r).coeff m = 0 :=
          notMem_support_iff.mp fun hmem =>
            hm ((mem_restrictDegree _ _ _).mp (multilinearize_mem r) m hmem)
        rw [hz, hz]
    · rfl

/-- Restricting to inputs with at most `d` ones recovers exactly the semantic jet of
order `d`. The original polynomials can have any degree. -/
theorem eval_bits_iff_components [DecidableEq ι] (p q : MvPolynomial ι R) (d : ℕ) :
    (∀ S : Finset ι, S.card ≤ d → eval (bitPoint (bits S)) p = eval (bitPoint (bits S)) q) ↔
    (∀ n ≤ d, homogeneousComponent n (multilinearize p) =
      homogeneousComponent n (multilinearize q)) := by
  rw [eval_bits_iff_coeff_of_downset p q (fun S => S.card ≤ d)
    (fun hsub hs => (card_le_card hsub).trans hs)]
  simp only [component_multilinearize_eq_iff]
  exact ⟨fun h _ hn S hS => h S (hS.le.trans hn), fun h S hS => h _ hS S rfl⟩

/-- An exact description of the Boolean ideal in the monomial basis. -/
theorem mem_boolIdeal_iff_sum_coeff [DecidableEq ι] (p : MvPolynomial ι R) :
    p ∈ boolIdeal ι R ↔ ∀ S : Finset ι, (∑ m ∈ p.support with m.support = S, p.coeff m) = 0 := by
  simp only [← coeff_multilinearize]
  have hz : multilinearize (0 : MvPolynomial ι R) = 0 :=
    multilinearize_eq_self (Submodule.zero_mem _)
  constructor
  · intro h S
    have heq := (sub_mem_boolIdeal_iff (p := p) (q := 0)).mp (by simpa using h)
    simp [heq, hz]
  · intro h
    rw [← sub_zero p, sub_mem_boolIdeal_iff]
    have heq (d : ℕ) : homogeneousComponent d (multilinearize p) =
        homogeneousComponent d (multilinearize 0) :=
      (component_multilinearize_eq_iff p 0 d).mpr fun S _ => by simp [h S, hz]
    rw [← sum_homogeneousComponent (multilinearize p)]
    simp only [heq, hz, map_zero, sum_const_zero]

end QGCT.BooleanSemantics
