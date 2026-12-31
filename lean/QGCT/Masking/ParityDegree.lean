module

public import QGCT.Masking.Recovery

/-!
# Parity under bounded-degree polynomial substitutions

An output polynomial representing parity even just by its signs must
have degree at least the parity weight. Under substitution into degree
d inputs its degree can grow by a factor of at most d.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Recovery

variable {ι σ : Type*}

theorem substitution_degree (P : MvPolynomial ι ℝ) (Q : ι → MvPolynomial σ ℝ)
    {d : ℕ} (hq : ∀ i, (Q i).totalDegree ≤ d) :
    (P.eval₂ C Q).totalDegree ≤ d * P.totalDegree := by
  change (eval₂Hom C Q P).totalDegree ≤ _
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial,Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have hd := Nat.mul_le_mul_left d (le_totalDegree hm)
  rw [Finsupp.sum,mul_sum] at hd
  apply le_trans _ hd
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hq i))

def parity (S : Finset ι) (b : ι → Bool) : ℝ := ∏ i ∈ S, sign (b i)

def signs (b : ι → Bool) (i : ι) : ℝ := sign (b i)

variable [DecidableEq ι]

def toggle (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun b j => if j = i then !(b j) else b j)
    (fun b => by funext j; by_cases h : j = i <;> simp [h])

@[simp] theorem toggle_same (i : ι) (b : ι → Bool) : toggle i b i = !(b i) := by
  change (if i = i then !(b i) else b i) = _
  simp

theorem toggle_other {i j : ι} (b : ι → Bool) (h : j ≠ i) : toggle i b j = b j :=
  ite_eq_right h

theorem parity_toggle {i : ι} {S : Finset ι} (h : i ∈ S) (b : ι → Bool) :
    parity S (toggle i b) = -parity S b := by
  have he : ∏ j ∈ S.erase i, sign (toggle i b j) = ∏ j ∈ S.erase i, sign (b j) :=
    prod_congr rfl fun j hj => congrArg sign (toggle_other b (mem_erase.mp hj).1)
  rw [parity,parity,← prod_erase_mul _ _ h,← prod_erase_mul _ (fun j => sign (b j)) h,
    he,toggle_same]
  cases b i <;> simp [sign]

variable [Fintype ι]

theorem parity_orthogonal (P : MvPolynomial ι ℝ) (S : Finset ι) (hd : P.totalDegree < S.card) :
    ∑ b : ι → Bool, eval (signs b) P * parity S b = 0 := by
  simp only [eval_eq,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have hl : m.support.card ≤ P.totalDegree := by
    refine le_trans ?_ (le_totalDegree hm)
    rw [Finsupp.sum]
    simpa using sum_le_sum (s := m.support) (fun i hi =>
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi) : 1 ≤ m i))
  obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬ S ⊆ m.support from
    fun h => hd.not_ge ((card_le_card h).trans hl))
  let F (b : ι → Bool) : ℝ :=
    P.coeff m * (∏ j ∈ m.support, signs b j ^ m j) * parity S b
  have he (b : ι → Bool) : F b = -F (toggle i b) := by
    have hp : ∏ j ∈ m.support, signs (toggle i b) j ^ m j =
        ∏ j ∈ m.support, signs b j ^ m j := by
      apply prod_congr rfl
      intro j hj
      have hj' : j ≠ i := by rintro rfl; contradiction
      rw [signs,signs,toggle_other _ hj']
    simp [F,hp,parity_toggle hi]
  have hs := Fintype.sum_equiv (toggle i) F (fun b => -F b) he
  rw [sum_neg_distrib] at hs
  change ∑ b, F b = 0
  linarith only [hs]

theorem parity_degree (P : MvPolynomial ι ℝ) (S : Finset ι)
    (h : ∀ b : ι → Bool, 0 < eval (signs b) P * parity S b) :
    S.card ≤ P.totalDegree := by
  by_contra! hd
  exact (sum_pos (fun b _ => h b) univ_nonempty).ne' (parity_orthogonal P S hd)

end Recovery

end QGCT.Masking
