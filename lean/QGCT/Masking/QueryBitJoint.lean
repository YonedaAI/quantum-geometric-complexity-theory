module

public import QGCT.Masking.QueryBitArithmetic
public import QGCT.Masking.QueryBitPrice

/-!
# One list, one binary comparison and one coherent trial

A separation obtained from the finite game has a single list of
positions and labels. The same list controls the quantum experiment,
all binary prices and the arithmetic threshold. The reporting task on
an explicitly supplied table has separate complexity lower bounds.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Quantum QGCT.Batch
open Cslib.QueryComplexity
open scoped Classical

namespace Coherent.Binary

open Amplifier

variable {n N m B t q s : ℕ} {u g : BooleanFunction n}
  {z : Fin m → BitString n} {H : BooleanFunction n → Prop} {E : Experiment n t}

structure Joint (B : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (H : BooleanFunction n → Prop) (E : Experiment n t) : Prop where
  bounded : Bounded B u z
  ready : Ready E
  formula : ∀ g, E.accept g = Amplifier.value B t u z g
  certificate : Certifies B u H E
  below : ∀ g, H g → (labelled u z).Below g t

theorem joint_of_witness (hw : Witness B t m u H) (ht : 0 < t) (hm : 0 < m)
    (hB : 0 < B) : ∃ z : Fin m → BitString n, ∃ E : Experiment n t, Joint B u z H E := by
  obtain ⟨z,hb,hh⟩ := hw
  have hr : Reads (fun n m B t D g => (B:ℝ)^2 * D.gain g t / ((2:ℝ)^n*m^(2*t))) :=
    fun _ _ _ _ _ => rfl
  obtain ⟨E,hE,hf⟩ := hr.experiment hm ht hb
  have he (g) : E.accept g = Amplifier.value B t u z g :=
    (hf g).trans (hr.labelled _ _ _ _ _ hm)
  refine ⟨z,E,hb,hE,he,⟨?_,?_,?_⟩,?_⟩
  · intro g a
    rw [he,he,Amplifier.value,Amplifier.value,Amplifier.translation]
  · rw [he,Amplifier.value,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hu := mul_le_mul_of_nonneg_left (response_self (k := t) u z)
      (by positivity : (0:ℝ) ≤ 2^n * (B:ℝ)^2)
    linarith only [hu]
  · intro g hg
    rw [he,Amplifier.value,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hu := mul_lt_mul_of_pos_left (hh g hg) (by positivity : (0:ℝ) < 2^n * (B:ℝ)^2)
    linarith only [hu]
  intro g hg
  rw [Probe.Below,labelled_gain]
  exact hh g hg

theorem Joint.separates (h : Joint B u z H E) (hg : H g)
    {A : Meter} {d : ℝ} (ha : Readout A d) :
    A n m B t (labelled u z) u = A n m B t (labelled u z) g + d := by
  obtain ⟨_,b,hb⟩ := ha
  simp only [hb,h.below g hg,labelled_high,ite_true,ite_false]

theorem Joint.resources (h : Joint B u z H E) (hg : H g)
    (e : BitString n ≃ Fin N) [NeZero N] :
    (N:ℝ) ≤ maximumPrice {low e (labelled u z) t} ∧
      N ≤ size (low e (labelled u z) t) ∧
      2^n ≤ 12*m*minimumBitQueries (low e (labelled u z) t)^2 ∧
      certificateComplexityAt (low e (labelled u z) t) (Table.encode e u) ≤ m := by
  have he := h.below g hg
  exact ⟨low_price e he,low_gate_count e he,
    bounded_queries e (fun _ => (low_iff e _ _).mp) ((low_iff e _ _).mpr he),
    high_certificate e u z t⟩

theorem joint_alternative [Fintype {g // H g}] (hc : Fintype.card {g // H g} ≤ 2^q)
    (hH : Valid H) (hB : 0 < B) (hr : Resolves n B t) (u : BooleanFunction n) :
    (∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = u) ∨
    ∃ z : Fin (tests n B q) → BitString n, ∃ E : Experiment n t, Joint B u z H E :=
  (Amplifier.alternative hc hH hB hr u).imp_right fun hw =>
    joint_of_witness hw hr.pos (by unfold tests Game.samples; positivity) hB

theorem joint_size (hB : 0 < B) (hr : Resolves n B t) (hs : 6*(n+1) ≤ s)
    (hu : reconstruction n B s < size u) :
    ∃ z : Fin (tests n B (circuitBits n s)) → BitString n,
      ∃ E : Experiment n t, Joint B u z (Moments.Small s) E := by
  apply (joint_alternative (small_card n s) (character_small hs) hB hr u).resolve_left
  rintro ⟨v,rfl⟩
  exact hu.not_ge (ensemble_bound v)

theorem joint_price (hB : 0 < B) (hr : Resolves n B t) (hs : 6*(n+1) ≤ s)
    (hu : reconstruction n B s < batchSize u) :
    ∃ z : Fin (tests n B (classExponent n s)) → BitString n,
      ∃ E : Experiment n t, Joint B u z (Cheap s) E := by
  apply (joint_alternative (H := Cheap s) (class_card n s)
    (character_cheap hs) hB hr u).resolve_left
  rintro ⟨v,rfl⟩
  exact hu.not_ge (Nat.ceil_le.mpr (batch_ensemble v))

end Coherent.Binary

end QGCT.Masking
