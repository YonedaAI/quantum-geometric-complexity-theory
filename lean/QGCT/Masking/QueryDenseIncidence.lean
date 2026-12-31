module

public import QGCT.Masking.QueryDenseGap
public import QGCT.Masking.QueryRobust

/-!
# Sensitivity for lists of XOR rows with arbitrary repetitions

A fixed address of an XOR of c translates sees edits in the union
of c translated locations. Applying the weighted query estimate to
that union costs one factor c, even when the row map has collisions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise
open scoped Classical

namespace Coherent.Dense

variable {I : Type*} {n t m c b : ℕ} {g : BooleanFunction n} {F : Finset I}
    (E : Experiment n t)

theorem signed_on (v : I → BooleanFunction n)
    (hb : ∀ a, #{i ∈ F | v i a ≠ g a} ≤ b) :
    |∑ i ∈ F, (E.accept g - E.accept (v i))| ≤ 4 * (t:ℝ)^2 * b := by
  let u (i : F) := combine g (v i.val)
  have hi (a : BitString n) :
      addressIncidence (fun _ => 1) (emptyTable n) u a ≤ b := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (hb a)
    rw [← sum_boole,← sum_attach F] at hh
    have he (i : F) : emptyTable n a ≠ u i a ↔ v i.val a ≠ g a := by
      change false ≠ (g a ^^ v i.val a) ↔ _
      cases g a <;> cases v i.val a <;> decide
    simp only [addressIncidence,he]
    exact hh
  have h := bitOracle_budget E.Z (emptyTable n) u (fun _ => 1) (fun _ => zero_le_one) b hi
  rw [empty_oracle] at h
  have hh := Coherent.bias (fun i => xor_involutive E.Z (u i)) h (by positivity)
    E.x E.unit (E.around g) t E.symm E.effect
  simp only [Experiment.original,u,Experiment.relative] at hh
  rw [← sum_attach F]
  exact hh

theorem absolute_on (v : I → BooleanFunction n)
    (hb : ∀ a, #{i ∈ F | v i a ≠ g a} ≤ b) :
    ∑ i ∈ F, |E.accept g - E.accept (v i)| ≤ 8 * (t:ℝ)^2 * b := by
  let p := fun i => 0 ≤ E.accept g - E.accept (v i)
  have hh (q : I → Prop) [DecidablePred q] :
      |∑ i ∈ F.filter q, (E.accept g - E.accept (v i))| ≤ 4 * (t:ℝ)^2 * b :=
    signed_on E v fun a => (card_le_card (filter_subset_filter _ (filter_subset q F))).trans (hb a)
  rw [← sum_filter_add_sum_filter_not F p]
  have h₁ := (abs_le.mp (hh p)).2
  have h₂ := neg_le.mp (abs_le.mp (hh (fun i => ¬ p i))).1
  rw [← sum_neg_distrib] at h₂
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring))
  exact (congrArg₂ (· + ·)
    (sum_congr rfl fun _ hf => abs_of_nonneg (mem_filter.mp hf).2)
    (sum_congr rfl fun _ hf => abs_of_neg (lt_of_not_ge (mem_filter.mp hf).2))).le

open Cycles (row row_sign observed)
open QGCT.Moments

theorem incident (a : Tuples n c) (hm : 0 < m) (x : BitString n) :
    #{f ∈ sphere g m | row f c a x ≠ row g c a x} ≤ c * (2^n-1).choose (m-1) := by
  let D := fun i => (sphere g m).filter fun f => f (shift (a i) x) ≠ g (shift (a i) x)
  have hh : {f ∈ sphere g m | row f c a x ≠ row g c a x} ⊆ univ.biUnion D := by
    intro f hf
    obtain ⟨hu,he⟩ := mem_filter.mp hf
    by_contra h
    have hl (i) : translates f (a i) x = translates g (a i) x :=
      of_not_not fun hi => h (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hu,hi⟩⟩)
    have hi := row_sign f a x
    simp only [hl,← row_sign] at hi
    exact he (by
      cases hx : row f c a x <;> cases hy : row g c a x <;> first | rfl | norm_num [hx,hy,sign] at hi)
  apply (card_le_card hh).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum fun i _ => sphere_incidence (g := g) hm (shift (a i) x)).trans
  simp

def distance (E : Experiment n t) (c : ℕ) (g f : BooleanFunction n) :=
  |observed E g c - observed E f c| / (2^n)^c

theorem sensitivity (g : BooleanFunction n) (c : ℕ) (hm : 0 < m) :
    2^n * (∑ f ∈ sphere g m, distance E c g f) ≤
      8 * c * (t:ℝ)^2 * m * ((2^n).choose m : ℝ) := by
  have hh (a : Tuples n c) :
      ∑ f ∈ sphere g m, |E.accept (row g c a) - E.accept (row f c a)| ≤
      8*(t:ℝ)^2*(c * ((2^n-1).choose (m-1):ℝ)) := by
    simpa only [Nat.cast_mul] using
      absolute_on E (fun f => row f c a) (g := row g c a) (incident a hm)
  simp only [distance,observed,← sum_sub_distrib,← sum_div]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..) (by positivity))
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hh a) (by positivity)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Tuples,BitString,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  rw [mul_assoc (8 * c * (t:ℝ)^2) (m:ℝ),← incidence_mul n hm]
  exact le_of_eq (by ring)

end Coherent.Dense

end QGCT.Masking
