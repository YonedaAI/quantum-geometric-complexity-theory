module

public import QGCT.Masking.EvenSelectors

/-!
# Exact degree of centered reconstruction from any order

On every odd-weight slice write s for the smaller color class. At a
fixed tensor order ℓ, exact recovery by polynomials of total degree d
is equivalent to floor(s/2) ≤ floor(ℓ/2) times d. The criterion is
unchanged if one also supplies all lower orders, or only demands that
the output signs be correct.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Recovery

variable {n t ℓ d : ℕ}

abbrev Entries (n ℓ : ℕ) := Σ j : Fin (ℓ+1), Fin j.val → BitString n

def through (n ℓ : ℕ) (f : BooleanFunction n) (i : Entries n ℓ) : ℝ :=
  moment f i.2

theorem top_coord (t : ℕ) (xs : Fin ℓ → BitString n) :
    Readout (through n ℓ) t 1 (fun f => tensor n ℓ f xs) :=
  Readout.coord (M := through n ℓ) ⟨⟨ℓ,by omega⟩,xs⟩

theorem through_complement (f : BooleanFunction n) (i : Entries n ℓ) :
    through n ℓ (complement f) i = (-1:ℝ)^i.1.val * through n ℓ f i :=
  moment_complement _ _

theorem selector_through_degree {A : Finset (BitString n)} {i : BitString n} (hi : i ∈ A)
    (P : MvPolynomial (Entries (n+1) ℓ) ℝ)
    (h : ∀ f : BooleanFunction (n+1), Phase.count f = A.card →
      0 < eval (through (n+1) ℓ f) P * sign (centered f (outputPoint A i))) :
    A.card - 1 ≤ 2 * (ℓ/2) * P.totalDegree := by
  let Q (z : Entries (n+1) ℓ) := evenPart (selectorMoments A z.2)
  have hq (z : Entries (n+1) ℓ) : (Q z).totalDegree ≤ 2 * (ℓ/2) :=
    (selectorEven_degree A z.2).trans (Nat.mul_le_mul_left _ (Nat.div_le_div_right
      (Nat.le_of_lt_succ z.1.isLt)))
  have hl : (A.erase i).card ≤ (-P.eval₂ C Q).totalDegree := by
    apply parity_degree
    intro b
    have he := h (selector A b) (selector_count A b)
    have hh : eval (signs b) ∘ Q = through (n+1) ℓ (selector A b) :=
      funext fun z => selectorEven_eval A z.2 b
    rw [centered_selector hi,mul_neg] at he
    rw [map_neg,← eval_assoc,hh,neg_mul]
    exact he
  rw [card_erase_of_mem hi,totalDegree_neg] at hl
  exact hl.trans (substitution_degree _ _ hq)

theorem through_lower_small (h : StrictSign (through (n+1) ℓ) t d) (ht : t ≤ 2^n) :
    t/2 ≤ ℓ/2*d := by
  by_cases hp : t = 0
  · simp [hp]
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (BitString n)).card by simpa [BitString] using ht)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨P,hp,he⟩ := h (outputPoint A i)
  have hl := (selector_through_degree hi P (fun f hf => he f (hf.trans ha))).trans
    (Nat.mul_le_mul_left _ hp)
  rw [mul_assoc] at hl
  omega

theorem through_lower (h : StrictSign (through n ℓ) t d) (ht : t ≤ 2^n) :
    min t (2^n-t) / 2 ≤ ℓ/2*d := by
  cases n with
  | zero => simp at ht ⊢; omega
  | succ n =>
    by_cases hu : t ≤ 2^n
    · have hl := through_lower_small h hu
      omega
    have hc : StrictSign (through (n+1) ℓ) (2^(n+1)-t) d :=
      h.of_complement (c := fun i => (-1:ℝ)^i.1.val) (by omega) through_complement
    have hl := through_lower_small hc (by rw [pow_succ]; omega)
    omega

theorem tensor_exact_iff (ho : Odd t) (ht : t ≤ 2^n) :
    Exact (tensor n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower (h.strictSign.change (top_coord t)) ht,tensor_exact ho ht⟩

theorem tensor_sign_iff (ho : Odd t) (ht : t ≤ 2^n) :
    StrictSign (tensor n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower (h.change (top_coord t)) ht,fun hd => (tensor_exact ho ht hd).strictSign⟩

theorem through_exact_iff (ho : Odd t) (ht : t ≤ 2^n) :
    Exact (through n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower h.strictSign ht,fun hd => (tensor_exact ho ht hd).change (top_coord t)⟩

theorem through_sign_iff (ho : Odd t) (ht : t ≤ 2^n) :
    StrictSign (through n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower h ht,fun hd => ((through_exact_iff ho ht).mpr hd).strictSign⟩

end Recovery

end QGCT.Masking
