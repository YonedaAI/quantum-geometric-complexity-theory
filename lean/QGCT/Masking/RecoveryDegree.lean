module

public import QGCT.Masking.PairSelectors

/-!
# Sharp degree for reconstructing the centered truth table

At odd weight t, the least possible degree for exact polynomial
recovery from all pair tensor entries is floor(min(t,2^n−t)/2).
The same lower bound holds even if each output polynomial need only
have the correct strict sign. The argument uses a restriction to
independent choices in disjoint pairs and parity orthogonality.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial Rigidity Recovery

variable {n t u d : ℕ}

theorem selector_degree {A : Finset (BitString n)} {i : BitString n} (hi : i ∈ A)
    (P : MvPolynomial (BitString (n+1)) ℝ)
    (h : ∀ f : BooleanFunction (n+1), Phase.count f = A.card →
      0 < eval (pairMeasurement f) P * sign (centered f (outputPoint A i))) :
    A.card - 1 ≤ 2 * P.totalDegree := by
  have hl : (A.erase i).card ≤ (-P.eval₂ C (selectorPairs A)).totalDegree := by
    apply parity_degree
    intro b
    have he := h (selector A b) (selector_count A b)
    rw [centered_selector hi] at he
    rw [map_neg,← eval_assoc,selectorPairs_eval,neg_mul]
    rwa [mul_neg] at he
  rw [card_erase_of_mem hi,totalDegree_neg] at hl
  exact hl.trans (substitution_degree _ _ (selectorPairs_degree A))

theorem RecoversSign.lower (h : RecoversSign (n+1) t d) (ht : t ≤ 2^n) :
    t/2 ≤ d := by
  by_cases hp : t = 0
  · simp [hp]
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (BitString n)).card by simpa [BitString] using ht)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨P,hp,he⟩ := h (outputPoint A i)
  have hl := selector_degree hi P (fun f hf => he f (hf.trans ha))
  omega

def fullCenter (n : ℕ) := center (fun _ : BitString n => true)

theorem shift_center_complement (f : BooleanFunction n) :
    shift (center f) (center (complement f)) = fullCenter n := by
  funext i
  apply zs_injective
  rw [shift,zs_xor,fullCenter,center_sign,center_sign,center_sign]
  simpa [Quantum.accepting,complement] using
    prod_filter_not_mul_prod_filter univ (fun x => f x = true) (fun x => zs (x i))

theorem centered_complement (f : BooleanFunction n) (x : BitString n) :
    centered (complement f) (shift (fullCenter n) x) = !(centered f x) := by
  have he : shift (center (complement f)) (shift (fullCenter n) x) = shift (center f) x := by
    rw [← shift_center_complement f]
    funext i
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  rw [centered,he]
  rfl

theorem pairMeasurement_complement (f : BooleanFunction n) :
    pairMeasurement (complement f) = pairMeasurement f := by
  have he (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]
  funext v
  simp [pairMeasurement,moment,Fin.prod_univ_two,complement,he]

theorem Recovers.of_complement (h : Recovers n u d) (ht : t + u = 2^n) :
    Recovers n t d := by
  intro x
  obtain ⟨P,hp,he⟩ := h (shift (fullCenter n) x)
  refine ⟨-P,by rwa [totalDegree_neg],?_⟩
  intro f hf
  have hh := he (complement f) (by rw [complement_count]; omega)
  rw [pairMeasurement_complement,centered_complement] at hh
  rw [map_neg,hh]
  cases centered f x <;> simp [Masking.sign]

theorem RecoversSign.of_complement (h : RecoversSign n u d) (ht : t + u = 2^n) :
    RecoversSign n t d := by
  intro x
  obtain ⟨P,hp,he⟩ := h (shift (fullCenter n) x)
  refine ⟨-P,by rwa [totalDegree_neg],?_⟩
  intro f hf
  have hh := he (complement f) (by rw [complement_count]; omega)
  rw [pairMeasurement_complement,centered_complement] at hh
  rw [map_neg]
  cases hx : centered f x <;> simp [hx,Masking.sign] at hh ⊢ <;> exact hh

theorem RecoversSign.degree (h : RecoversSign n t d) (ht : t ≤ 2^n) :
    min t (2^n-t) / 2 ≤ d := by
  cases n with
  | zero => simp at ht ⊢; omega
  | succ n =>
    by_cases hu : t ≤ 2^n
    · have hl := h.lower hu
      rw [pow_succ]
      omega
    have hc : RecoversSign (n+1) (2^(n+1)-t) d := h.of_complement (by omega)
    have hl := hc.lower (by rw [pow_succ]; omega)
    omega

theorem recovers_iff (ho : Odd t) (ht : t ≤ 2^n) :
    Recovers n t d ↔ min t (2^n-t) / 2 ≤ d := by
  refine ⟨fun h => h.sign.degree ht, fun hd => ?_⟩
  by_cases he : t ≤ 2^n-t
  · rw [min_eq_left he] at hd
    exact recovers ho hd
  rw [min_eq_right (by omega)] at hd
  cases n with
  | zero => exact recovers ho (by simp at ht;omega)
  | succ n =>
    have hh : Odd (2^(n+1)-t) := by
      obtain ⟨k,hk⟩ := ho
      refine ⟨2^n-k-1,?_⟩
      rw [pow_succ] at ht ⊢
      omega
    exact (recovers hh hd).of_complement (by omega)

theorem recoversSign_iff (ho : Odd t) (ht : t ≤ 2^n) :
    RecoversSign n t d ↔ min t (2^n-t) / 2 ≤ d :=
  ⟨fun h => h.degree ht,fun hd => ((recovers_iff ho ht).mpr hd).sign⟩

theorem CorrectRoot.degree {P : Polynomial ℝ} (ho : Odd t) (h : CorrectRoot t P) :
    t/2 ≤ P.natDegree := by
  have hr : Recovers (t+1) t P.natDegree := by
    intro x
    refine ⟨rootPolynomial P t x,rootPolynomial_degree P t x,?_⟩
    intro f hf
    rw [← hf] at ho h
    simpa only [hf] using rootPolynomial_eval ho h x
  exact hr.sign.lower (Nat.lt_two_pow_self.le)

theorem squareDecode_degree (ho : Odd t) : (squareDecode t).natDegree = t/2 :=
  le_antisymm (squareDecode_degree_le _) ((squareDecode_correct _).degree ho)

end QGCT.Masking
