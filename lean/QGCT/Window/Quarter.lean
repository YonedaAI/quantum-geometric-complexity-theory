module

public import QGCT.Window.Tolerance

/-!
# The sharp quarter-error threshold for scalar agreement readings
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

variable {ε : ℝ}

theorem complementary_counts (D : Probe n m) (g : BooleanFunction n) (a : BitString n) :
    Phase.count (flags D g a) + Phase.count (flags D (fun x => !(g x)) a) = m := by
  have he : flags D (fun x => !(g x)) a = fun i => !(flags D g a i) := by
    funext i
    have hb : ∀ a b : Bool, decide (a = !b) = !(decide (a = b)) := by decide
    exact hb _ _
  rw [he]
  simpa [Phase.count, Quantum.accepting] using
    card_filter_add_card_filter_not (s := univ) (fun i => flags D g a i = true)

theorem below_quarter (he : 0 ≤ ε) (hm : 0 < m) (h : Witness (stable ε) m f H)
    (h₀ : H (fun _ => false)) (h₁ : H (fun _ => true)) : ε < 1/4 := by
  obtain ⟨z,hz⟩ := h
  let a : BitString n := fun _ => false
  have h₀' := (stable_count he hm _).mp (hz _ h₀ a)
  have h₁' := (stable_count he hm _).mp (hz _ h₁ a)
  have hc : (Phase.count (flags (labelled f z) (fun _ => false) a) : ℝ) +
      Phase.count (flags (labelled f z) (fun _ => true) a) = m := by
    exact_mod_cast complementary_counts (labelled f z) (fun _ => false) a
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ m from Nat.cast_nonneg _)
  linarith

def Schedule (v : ℕ → ℝ) (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, Witness (stable (v n)) (tests n (n+2) (circuitBits n (n^d)))
    (F n) (Small (n^d))

def edge (n : ℕ) : ℝ := (n+1:ℝ)/(4*(n+2:ℝ))

theorem edge_pos (n : ℕ) : 0 < edge n := by unfold edge; positivity

theorem edge_eq (n : ℕ) : 4*edge n*((n+2:ℕ):ℝ) = ((n+2:ℕ):ℝ) - 1 := by
  unfold edge
  push_cast
  field_simp
  ring

theorem schedule_sound {v : ℕ → ℝ} {F : Tables} (hv : ∀ n, 0 ≤ v n) (h : Schedule v F) :
    ¬ PolynomiallyBounded (fun n => Moments.size (F n)) := by
  rintro ⟨d,hd⟩
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp hd
  obtain ⟨n,hn,ha⟩ := h d t
  exact stable_excludes (hv n) (by unfold tests Game.samples; positivity) ha (ht n hn)

theorem schedule_complete {v : ℕ → ℝ} {F : Tables}
    (hv : ∀ n, 0 ≤ v n) (hw : ∀ᶠ n in Filter.atTop, v n ≤ edge n)
    (hf : ¬ PolynomiallyBounded (fun n => Moments.size (F n))) : Schedule v F := by
  intro d t
  by_contra! h
  apply hf
  apply (reconstruction_poly (s := fun n => n^d) (B := fun n => n+2)
    (by fun_prop) (by fun_prop)).mono
  filter_upwards [Filter.eventually_ge_atTop t,hw] with n hn he
  have h' : 4*v n*((n+2:ℕ):ℝ) ≤ ((n+2:ℕ):ℝ) - 1 := by
    rw [← edge_eq]
    gcongr
  exact le_of_not_gt fun hh => h n hn (stable_large (hv n) (Nat.succ_pos _) h' hh)

theorem edge_iff (F : Tables) :
    Schedule edge F ↔ ¬ PolynomiallyBounded (fun n => Moments.size (F n)) :=
  ⟨schedule_sound fun n => (edge_pos n).le,
    schedule_complete (fun n => (edge_pos n).le) (Filter.Eventually.of_forall fun _ => le_rfl)⟩

theorem reaches (h : ε < 1/4) : ∀ᶠ n in Filter.atTop, ε ≤ edge n := by
  obtain ⟨t,ht⟩ := exists_nat_gt (1 / (1-4*ε))
  filter_upwards [Filter.eventually_ge_atTop t] with n hn
  have he : (1:ℝ)/(1-4*ε) < n+2 :=
    ht.trans ((Nat.cast_le.mpr hn).trans_lt (by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < 1-4*ε)] at he
  rw [edge,le_div_iff₀ (by positivity)]
  linarith

theorem quarter_iff (F : Tables) (he : 0 ≤ ε) :
    Schedule (fun _ => ε) F ↔
      ε < 1/4 ∧ ¬ PolynomiallyBounded (fun n => Moments.size (F n)) := by
  constructor
  · intro h
    refine ⟨?_,schedule_sound (fun _ => he) h⟩
    obtain ⟨n,_,ha⟩ := h 0 0
    refine below_quarter he (by unfold tests Game.samples; positivity) ha ?_ ?_
    · rw [pow_zero]
      exact (Synthesis.const (s := inputs n) false).complexity_le
    · rw [pow_zero]
      exact (Synthesis.const (s := inputs n) true).complexity_le
  rintro ⟨hw,hf⟩
  exact schedule_complete (fun _ => he) (reaches hw) hf
end QGCT.Window
