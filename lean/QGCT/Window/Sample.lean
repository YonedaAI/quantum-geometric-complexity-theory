module

public import QGCT.Moments.Classes
public import QGCT.Moments.Experiment

/-!
# A single list of labelled rows with constant agreement margin
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

/-- Keep the translation as a parameter.  Each experiment has only m
outcomes, irrespective of the number of possible translations. -/
def flags (D : Probe n m) (g : BooleanFunction n) (a : BitString n) (i : Fin m) : Bool :=
  decide (D.label i = g (shift a (D.row i)))

def Moderate (b : Fin m → Bool) : Prop :=
  m < 4 * Phase.count b ∧ 4 * Phase.count b < 3*m

abbrev Reading := (m : ℕ) → (Fin m → Bool) → Prop

/-- A readout may be arbitrary in the intermediate band. -/
structure Reliable (T : Reading) : Prop where
  accepts : ∀ {m : ℕ}, 0 < m → ∀ b : Fin m → Bool, Moderate b → T m b
  excludes : ∀ {m : ℕ}, 0 < m → ¬ T m (fun _ => true)

def Witness (T : Reading) (m : ℕ) (f : BooleanFunction n)
    (H : BooleanFunction n → Prop) : Prop :=
  ∃ z : Fin m → BitString n, ∀ g, H g → ∀ a, T m (flags (labelled f z) g a)

def balanced : Reading := fun _ b => Moderate b

theorem all_count (m : ℕ) : Phase.count (fun _ : Fin m => true) = m := by
  simp [Phase.count,Quantum.accepting]

theorem reliable_balanced : Reliable balanced where
  accepts _ _ h := h
  excludes := by
    intro m hm h
    have h' := h.2
    rw [all_count] at h'
    omega

theorem Witness.excludes {T : Reading} (h : Witness T m f H) (ht : Reliable T)
    (hm : 0 < m) : ¬ H f := by
  obtain ⟨z,hz⟩ := h
  intro hf
  apply ht.excludes hm
  have he : flags (labelled f z) f (fun _ => false) = fun _ => true := by
    funext i
    have ht : shift (fun _ => false) (z i) = z i := by funext j; simp [shift]
    simp [flags,labelled,ht]
  rw [← he]
  exact hz f hf _

theorem marked_count (z : Fin m → BitString n) (f g : BooleanFunction n) (a : BitString n) :
    correlation f z g a =
      2 * (Phase.count (flags (labelled f z) g a) : ℝ) - m := by
  have ht (i : Fin m) : sign (f (z i)) * sign (g (shift a (z i))) =
      2 * (if flags (labelled f z) g a i then (1:ℝ) else 0) - 1 := by
    cases he : f (z i) <;> cases ht : g (shift a (z i)) <;>
      norm_num [flags,labelled,he,ht,sign]
  simp only [correlation,ht,sum_sub_distrib,← Finset.mul_sum,sum_boole,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Phase.count,Quantum.accepting]

theorem balanced_iff (z : Fin m → BitString n) (f g : BooleanFunction n) (a : BitString n) :
    Moderate (flags (labelled f z) g a) ↔ 2 * |correlation f z g a| < m := by
  rw [marked_count, ← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
  unfold Moderate
  constructor
  · rintro ⟨hl,hu⟩
    have hl' : (m:ℝ) < 4 * (Phase.count (flags (labelled f z) g a) : ℝ) := by
      exact_mod_cast hl
    have hu' : 4 * (Phase.count (flags (labelled f z) g a) : ℝ) < 3 * m := by
      exact_mod_cast hu
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    have hl' : (m:ℝ) < 4 * (Phase.count (flags (labelled f z) g a) : ℝ) := by linarith
    have hu' : 4 * (Phase.count (flags (labelled f z) g a) : ℝ) < 3 * m := by linarith
    exact ⟨by exact_mod_cast hl',by exact_mod_cast hu'⟩

theorem sample_size (n q : ℕ) : tests n 2 q = 64*(q+n+2) := by
  unfold tests Game.samples
  ring

theorem length_pos (n q : ℕ) : 0 < tests n 2 q := by
  rw [sample_size]
  omega

theorem sample_or_vote [Fintype {g // H g}] (hH : Fintype.card {g // H g} ≤ 2^q)
    (f : BooleanFunction n) :
    (∃ v : Fin (Game.samples 2 n) → Candidate H, majority (fun i => vote (v i)) = f) ∨
      Witness balanced (tests n 2 q) f H := by
  have hA (x : BitString n) (c : Candidate H) : |score f x c| ≤ 1 := by
    simp [Moments.score,abs_mul,sign_abs]
  rcases Game.alternative hA (by decide : 0 < 2) (rows n).le (candidate_bound hH)
      with ⟨v,hv⟩|⟨z,hz⟩
  · exact Or.inl ⟨v,correct v hv⟩
  refine Or.inr ⟨z,fun g hg a => (balanced_iff z f g a).mpr ?_⟩
  exact_mod_cast too_small z hz hg a

theorem Witness.read {T : Reading} (h : Witness balanced m f H) (ht : Reliable T)
    (hm : 0 < m) : Witness T m f H := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun g hg a => ht.accepts hm _ (hz g hg a)⟩
end QGCT.Window
