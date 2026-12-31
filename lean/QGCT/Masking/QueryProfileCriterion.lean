module

public import QGCT.Masking.QueryProfiles

/-!
# Joint arithmetic, transmission, and measurement criterion

Fix one observation model once and for all. Test every signed list of
the prescribed polynomial length whose Walsh bound permits the given
polynomial amplification. Errors are taken after normalization, in the
units of an acceptance probability.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Coherent.Amplifier

variable {n m t B : ℕ} {f g : BooleanFunction n} {ε : ℝ} {A : Meter}

def Compares (A : Meter) (f g : BooleanFunction n) (t B m : ℕ) (ε : ℝ) : Prop :=
  ∀ (u : BooleanFunction n) (z : Fin m → BitString n), Bounded B u z →
    |A n m B t (Moments.labelled u z) f - A n m B t (Moments.labelled u z) g| ≤ ε

theorem Reads.compares (ha : Reads A) (hm : 0 < m) :
    Compares A f g t B m ε ↔ Checks f g t B m ε := by
  simp only [Compares,Checks,fun u z h => ha.labelled B t u z h hm]

theorem Reads.experiment (ha : Reads A) (hm : 0 < m) (ht : 0 < t)
    {u : BooleanFunction n} {z : Fin m → BitString n} (hb : Bounded B u z) :
    ∃ E : Experiment n t, Ready E ∧ ∀ g, E.accept g = A n m B t (Moments.labelled u z) g := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  let _ : Nonempty (Index m d) := ⟨fun _ => ⟨0,hm⟩⟩
  refine ⟨trial hb hm d,⟨start_waits n m d,ray_projection _ _,?_⟩,fun g => ?_⟩
  · intro h a
    rw [trial_formula,trial_formula,translation]
  rw [ha.labelled _ _ _ _ _ hm,trial_formula]
  rfl

def PreservesBoth (A : Meter) (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∃ B M : ℕ → ℕ, PolynomiallyBounded B ∧ PolynomiallyBounded M ∧ (∀ᶠ n in atTop, 0 < M n) ∧
    ∀ F G : Tables, (∀ᶠ n in atTop, Compares A (F n) (G n) (T n) (B n) (M n) (e n)) →
      (PolynomiallyBounded (fun n => size (F n)) ↔ PolynomiallyBounded (fun n => size (G n))) ∧
      (PolynomiallyBounded (fun n => batchSize (F n)) ↔
        PolynomiallyBounded (fun n => batchSize (G n)))

theorem Reads.criterion (ha : Reads A) (T : ℕ → ℕ) {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    PreservesBoth A T e ↔ Adequate T e := by
  constructor
  · rintro ⟨B,M,hb,hm,hpos,h⟩
    have hw : WeakList T B M e := by
      intro F G hh hg
      apply batch_poly_of_size
      exact (h F G ((hh.and hpos).mono fun _ hn => (ha.compares hn.2).mpr hn.1)).1.mpr hg
    exact hw.necessary he hb hm
  intro h
  obtain ⟨D,hD,hM,hde,hs,hp⟩ := sufficient h
  let M := fun n => width n (D n)
  have hpos : ∀ᶠ n in atTop, 0 < M n := hde.mono fun n hn => width_pos n hn
  refine ⟨D,M,hD,hM,hpos,fun F G hfg => ?_⟩
  have hh := (hfg.and hpos).mono fun _ hn => (ha.compares hn.2).mp hn.1
  exact ⟨hs F G hh,hp F G hh⟩

end Coherent.Amplifier

end QGCT.Masking
