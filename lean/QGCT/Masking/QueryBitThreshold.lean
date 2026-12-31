module

public import QGCT.Masking.QueryBitRecovery

/-!
# Sharp absolute tolerance for one-bit readouts

Up to polynomial resource status, one polynomial list length suffices
exactly at order Ω(n/log n) and eventual error below the fixed gap.
At coincident sites the gap is zero, so no nonnegative tolerance works.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter Asymptotics

namespace Coherent.Binary

open Amplifier

variable {A : Meter} {d : ℝ} {e : ℕ → ℝ} {T B M : ℕ → ℕ}

/-- Even the weak size-to-price implication forces both parameters. -/
theorem Readout.necessary (ha : Readout A d) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (h : ∀ F G : Tables, (∀ᶠ n in atTop, Compares A (F n) (G n) (T n) (B n) (M n) (e n)) →
      PolynomiallyBounded (fun n => size (G n)) → PolynomiallyBounded (fun n => batchSize (F n))) :
    (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
      ∀ᶠ n in atTop, e n < d := by
  constructor
  · obtain ⟨F,G,hfg,hg,_,hf⟩ := exists_scale_test (fun n => 2*T n)
    have hb := h F G (he.mono fun n hn => ha.agrees (hfg n).agreement hn)
      (easyBudget_poly.mono_of_le hg)
    exact ((scale_iff_bigO _).mp (hf.mp hb)).trans (double_order_bigO T)
  have ht : Transfer 0 (fun n f g => Compares A f g (T n) (B n) (M n) (e n)) batchSize := by
    intro F G hf
    exact h F G (hf.mono fun _ hn => hn.2)
      (Layers.Bounded.size (R := fun _ => 0) ⟨0,Eventually.of_forall fun _ => le_rfl⟩
        (hf.mono fun _ hn => hn.1))
  have hr : ∀ᶠ n in atTop, Compares A (emptyTable n) (emptyTable n) (T n) (B n) (M n) (e n) := by
    filter_upwards [he] with n hn
    intro u z _
    simpa using hn
  filter_upwards [ht.nontrivial hr] with n hn
  exact lt_of_not_ge fun h' => hn fun _ => ha.full h'

theorem Readout.sufficient (ha : Readout A d)
    (ho : (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)))
    (he : ∀ᶠ n in atTop, e n < d) : PreservesBoth A T e := by
  have ha' : Adequate T (fun _ => 0) :=
    ⟨ho,fun _ => 0,by fun_prop,Eventually.of_forall fun _ => by simp⟩
  obtain ⟨D,hD,hM⟩ := ha'.margin
  let L := fun n => Amplifier.width n (D n)
  have hh (cost : {n : ℕ} → BooleanFunction n → ℕ)
      (hc : ∀ n (f g : BooleanFunction n), Compares A f g (T n) (D n) (L n) (e n) →
        e n < d → 0 < D n → Resolves n (D n) (T n) →
        cost f ≤ reconstruction n (D n) (cost g+6*(n+1)))
      (F G : Tables) (hf : ∀ᶠ n in atTop, Compares A (F n) (G n) (T n) (D n) (L n) (e n))
      (hg : PolynomiallyBounded (fun n => cost (G n))) :
      PolynomiallyBounded (fun n => cost (F n)) := by
    have hp : PolynomiallyBounded (fun n => cost (G n)+6*(n+1)) := by fun_prop
    apply (reconstruction_poly hp hD).mono
    filter_upwards [hM,hf,he] with n hn hu hv
    exact hc n _ _ hu hv hn.1 hn.2.1
  have hs := hh size (fun _ _ _ h h' hb hr => (ha.transfer h' h hb hr).1)
  have hp := hh batchSize (fun _ _ _ h h' hb hr => (ha.transfer h' h hb hr).2)
  refine ⟨D,L,hD,by simp only [L,Amplifier.width_eq]; fun_prop,
    hM.mono (fun _ hn => width_pos _ hn.1),fun F G h => ?_⟩
  have h' := h.mono fun _ hn => compares_symm hn
  exact ⟨⟨hs G F h',hs F G h⟩,⟨hp G F h',hp F G h⟩⟩

theorem Readout.criterion (ha : Readout A d) (T : ℕ → ℕ)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    PreservesBoth A T e ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
      ∀ᶠ n in atTop, e n < d := by
  constructor
  · rintro ⟨B,M,_,_,_,h⟩
    exact ha.necessary (B := B) (M := M) he fun F G hh hg =>
      batch_poly_of_size ((h F G hh).1.mpr hg)
  exact fun h => ha.sufficient h.1 h.2

theorem binary_criterion {P : Type*} [PseudoMetricSpace P] (a b : P)
    (K : Type*) [Field K] (T : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    PreservesBoth (binaryPrice a b K) T e ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧
      ∀ᶠ n in atTop, e n < dist a b :=
  (binary_readout a b K).criterion T he

end Coherent.Binary

end QGCT.Masking
