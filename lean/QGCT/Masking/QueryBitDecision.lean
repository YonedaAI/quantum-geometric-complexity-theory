module

public import QGCT.Masking.QueryBitClassical

/-!
# Bounded-error quantum cost of certifying a binary price

Insert a translated copy of all labels into an arbitrary table. The
result is always on the high side. Across the entire family, every
input address changes on at most m members counting repetitions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise

namespace Coherent

variable {n N m t q : ℕ}

theorem Experiment.indexed (E : Experiment n q) {I : Type*} [Fintype I]
    {f : I → BooleanFunction n} {g : BooleanFunction n} {b : ℕ}
    (hb : ∀ a, #{i | f i a ≠ g a} ≤ b) :
    |∑ i, (E.accept g - E.accept (f i))| ≤ 4 * (q:ℝ)^2 * b := by
  let u := fun i => combine g (f i)
  have hi (a : BitString n) :
      addressIncidence (fun _ => 1) (emptyTable n) u a ≤ b := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (hb a)
    rw [← sum_boole] at hh
    have he (i) : emptyTable n a ≠ u i a ↔ f i a ≠ g a := by
      change false ≠ (g a ^^ f i a) ↔ _
      cases g a <;> cases f i a <;> decide
    simpa only [addressIncidence,he] using hh
  have h := bitOracle_budget E.Z (emptyTable n) u (fun _ => 1) (fun _ => zero_le_one) b hi
  rw [empty_oracle] at h
  have hh := bias (fun i => xor_involutive E.Z (u i)) h (by positivity) E.x E.unit
    (E.around g) q E.symm E.effect
  simpa only [original,u,relative,accept] using hh

namespace Binary

variable {z : Fin m → BitString n} {u g : BooleanFunction n}

theorem translated (u g : BooleanFunction n) (z : Fin m → BitString n) (a : BitString n) :
    (labelled u z).Below (translates g a) t ↔ (labelled u z).Below g t := by
  rw [Probe.Below,Probe.Below,labelled_gain,labelled_gain,Amplifier.translation]

def overwrite (u g : BooleanFunction n) (z : Fin m → BitString n)
    (a x : BitString n) : Bool :=
  if shift a x ∈ univ.image z then u (shift a x) else g x

theorem overwrite_high (u g : BooleanFunction n) (z : Fin m → BitString n) (a : BitString n) :
    ¬ (labelled u z).Below (overwrite u g z a) t := by
  rw [← translated _ _ _ a]
  apply high_of_labels
  intro i
  simp [translates,overwrite,mem_image_of_mem z (mem_univ i)]

theorem overwrite_incidence (u g : BooleanFunction n) (z : Fin m → BitString n)
    (x : BitString n) : #{a | overwrite u g z a x ≠ g x} ≤ m := by
  apply le_trans _ (show #(univ.image (fun i => shift x (z i))) ≤ m from
    card_image_le.trans (by simp))
  apply card_le_card
  intro a ha
  have hn := (mem_filter.mp ha).2
  have hs : shift a x ∈ univ.image z := by
    by_contra he
    exact hn (by simp [overwrite,he])
  obtain ⟨i,_,hi⟩ := mem_image.mp hs
  exact mem_image.mpr ⟨i,mem_univ _,by rw [hi,shift_comm a,shift_twice]⟩

theorem detection (E : Experiment n q) {δ : ℝ}
    (h : ∀ f, ¬ (labelled u z).Below f t → δ ≤ E.accept g - E.accept f) :
    (2:ℝ)^n * δ ≤ 4*q^2*(m:ℝ) := by
  have he := E.indexed (overwrite_incidence u g z)
  have hu := sum_le_sum (s := (univ : Finset (BitString n)))
    (fun a _ => h _ (overwrite_high u g z a))
  rw [sum_const,card_univ,rows,nsmul_eq_mul] at hu
  push_cast at hu
  exact hu.trans ((le_abs_self _).trans he)

theorem bounded_queries [NeZero N] (e : BitString n ≃ Fin N) {R : BooleanFunction N}
    (hR : ∀ f, R (Table.encode e f) = true → (labelled u z).Below f t)
    (hg : R (Table.encode e g) = true) :
    2^n ≤ 12*m*minimumBitQueries R^2 := by
  obtain ⟨Z,inst,B,hB⟩ := minimumBitQueries_spec R
  let E := Table.experiment e B (minimumBitQueries R)
  have hl := hB (Table.encode e g)
  rw [ite_eq_left hg] at hl
  have hh (f) (hf : ¬ (labelled u z).Below f t) :
      (1:ℝ)/3 ≤ E.accept g - E.accept f := by
    have hu := hB (Table.encode e f)
    rw [ite_eq_right (mt (hR f) hf)] at hu
    unfold E
    rw [Table.accept,Table.accept]
    linarith
  have he := detection E hh
  exact_mod_cast (show (2:ℝ)^n ≤ 12*m*(minimumBitQueries R:ℝ)^2 by linarith only [he])

end Binary
end Coherent

end QGCT.Masking
