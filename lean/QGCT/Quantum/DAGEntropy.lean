module

public import QGCT.Quantum.DAGForecast
public import QGCT.Quantum.SparseCode

/-!
# A lower bound on causal prediction errors

Count a port once on a row when at least one valid query defeats its
predictor. A correction table on that port has at most 2^(2^b) possible
values when the port depends on b feedback bits. The bound below uses
a uniform average over complete data rows.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.DAGCut

variable {n : ℕ} {σ : Signature} {C : Circuit σ n 1} {D : Finset (Fin n)}
  (K : DAGCut C D) {J : Type*}

def errors (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (P : K.Forecast J) : Finset ↥(K.ports true) := by
  classical
  exact univ.filter fun w => ¬K.correct I x y P w

theorem mem_errors (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (P : K.Forecast J) (w : ↥(K.ports true)) :
    w ∈ K.errors I x y P ↔
      ∃ j, K.sent I true (mix D x (y j)) w ≠ P w j (K.batch I x y w) := by
  classical
  simp [errors,correct]

lemma errors_eq (I : Interpretation σ Bool) (x : BitString n) (y : J → BitString n)
    (P : K.Forecast J) :
    SparseCode.misses (K.corrections I x y P) = (K.errors I x y P).card := by
  classical
  have he : (univ.filter fun w => K.corrections I x y P w = none) = (K.errors I x y P)ᶜ := by
    ext w
    simp [errors,corrections]
  rw [SparseCode.misses,SparseCode.hits,he,card_compl,Nat.sub_sub_self (card_le_univ _)]

lemma table_card (w : ↥(K.ports true)) :
    Fintype.card (K.Table w) = 2 ^ (2 ^ (K.feedback w.val).card) := by
  simp only [Table,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

variable [Fintype J] [DecidableEq J] {I : Interpretation σ Bool} {f : BooleanFunction n}

theorem forecast_weighted (hc : C.Computes I (single f)) (x : (J → Bool) → BitString n)
    (y : J → BitString n) (h : ∀ d j, f (mix D (x d) (y j)) = d j) (P : K.Forecast J)
    (L : ↥(K.ports true) → ℕ) :
    ∑ d, ∏ w ∈ (K.errors I (x d) y P)ᶜ, L w ≤
      ∏ w : ↥(K.ports true), (L w + 2 ^ (2 ^ (K.feedback w.val).card)) := by
  classical
  have ht := SparseCode.weighted _ (K.corrections_injective hc x y h P) L
  simp only [table_card] at ht
  apply le_trans _ ht
  apply sum_le_sum
  intro d _
  have he : (K.errors I (x d) y P)ᶜ = univ.filter fun w => K.correct I (x d) y P w := by
    ext
    simp [errors]
  rw [he, prod_filter]
  apply le_of_eq
  apply prod_congr rfl
  intro w _
  by_cases hw : K.correct I (x d) y P w <;> simp [corrections,hw]

/-- No assumptions on the predictors except their causal information.
The left and right sides are multiplied by the number of rows. -/
theorem forecast_entropy (hc : C.Computes I (single f)) (x : (J → Bool) → BitString n)
    (y : J → BitString n) (h : ∀ d j, f (mix D (x d) (y j)) = d j) (P : K.Forecast J)
    {b r t : ℕ} (hb : ∀ w ∈ K.ports true, (K.feedback w).card ≤ b)
    (hr : 2*r*2^(2^b) ≤ 2^t) :
    r*Fintype.card J*2^Fintype.card J ≤
      (K.ports true).card*2^Fintype.card J + r*t*∑ d, (K.errors I (x d) y P).card := by
  have ha (w : ↥(K.ports true)) : Fintype.card (K.Table w) ≤ 2^(2^b) := by
    rw [table_card]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (hb _ w.property))
  have hx : Fintype.card (J → Bool) = 2^Fintype.card J := by simp
  simpa only [hx,errors_eq,Fintype.card_coe] using
    SparseCode.entropy _ (K.corrections_injective hc x y h P) hx ha hr

/-- One common data assignment defeats the predictions on many distinct
ports. Different addresses may witness the errors on different ports. -/
theorem forecast_row (hc : C.Computes I (single f)) (x : (J → Bool) → BitString n)
    (y : J → BitString n) (h : ∀ d j, f (mix D (x d) (y j)) = d j) (P : K.Forecast J)
    {b r t : ℕ} (hb : ∀ w ∈ K.ports true, (K.feedback w).card ≤ b)
    (hr : 2*r*2^(2^b) ≤ 2^t) :
    ∃ d, r*Fintype.card J ≤ (K.ports true).card + r*t*(K.errors I (x d) y P).card := by
  have ht := K.forecast_entropy hc x y h P hb hr
  obtain ⟨d,_,hd⟩ := exists_max_image univ (fun d => (K.errors I (x d) y P).card)
    (univ_nonempty (α := J → Bool))
  have hu : (∑ e, (K.errors I (x e) y P).card) ≤ 2^Fintype.card J*(K.errors I (x d) y P).card := by
    simpa using sum_le_sum hd
  refine ⟨d,Nat.le_of_mul_le_mul_right ?_ (show 0 < 2^Fintype.card J by positivity)⟩
  linarith only [ht,Nat.mul_le_mul_left (r*t) hu]

end QGCT.Quantum.DAGCut
