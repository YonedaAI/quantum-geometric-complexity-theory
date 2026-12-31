module

public import QGCT.Masking.QueryMixedCut

/-!
# Arithmetic precision with a varying family of closed places

The observations are complex coefficients in the actual constant
extension. For a fixed error base b, an order contributes if some
available place has odd return and c cycles with 2^(c+1) ≤ b².
The endpoint qualification only involves positive even cycle counts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField PowerSeries Filter
open scoped Classical PowerSeries.WithPiTopology

namespace Coherent.Mixed

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K)) {b : ℝ}

def cycles (H : Subgroup (Gal(Extension K p m / K))) (W : ℕ → ℕ → Set (Place K)) :
    Schedule := fun n d =>
  {c | ∃ P ∈ W n d, Magnitude.active H P ∧ c = Nat.gcd H.index (degree P)}

def visible (H : Subgroup (Gal(Extension K p m / K))) (W : ℕ → ℕ → Set (Place K))
    (b : ℝ) (n : ℕ) :=
  {d | ∃ P ∈ W n d, Magnitude.active H P ∧ 2^(Nat.gcd H.index (degree P)+1) ≤ b^2}

def places (b : ℝ) : Magnitude.Tests := fun n f g => ∀ d, ∀ P ∈ W n d,
  ∀ xs : Fin d → BitString n,
  ‖coeff (degree P) (probeFactor h s (Magnitude.tuple f xs) P) -
    coeff (degree P) (probeFactor h t (Magnitude.tuple g xs) P)‖ /
    (2^n)^(Nat.gcd H.index (degree P)) ≤ 1/b^n

theorem active_gap {n d : ℕ} {P : Place K} (hp : Magnitude.active H P)
    (f g : BooleanFunction n) (xs : Fin d → BitString n) :
    ‖coeff (degree P) (probeFactor h s (Magnitude.tuple f xs) P) -
      coeff (degree P) (probeFactor h t (Magnitude.tuple g xs) P)‖ =
      |moment f xs ^ Nat.gcd H.index (degree P) - moment g xs ^ Nat.gcd H.index (degree P)| := by
  rw [Magnitude.coefficient h s hp,Magnitude.coefficient h t hp,neg_sub_neg,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

theorem places_eq (hb : 0 < b) : places h s t W b = Reads (cycles H W) b := by
  funext n f g
  apply propext
  constructor
  · rintro he d _ ⟨P,hP,hp,rfl⟩ xs
    rw [← active_gap h s t hp]
    exact he d P hP xs
  intro he d P hP xs
  by_cases hp : Magnitude.active H P
  · rw [active_gap h s t hp]
    exact he d _ ⟨P,hP,hp,rfl⟩ xs
  have hh := (probeFactor_eq_iff h s t (Magnitude.tuple f xs)
    (Magnitude.tuple g xs) P).mpr (Or.inl (Nat.not_odd_iff_even.mp hp))
  rw [hh,sub_self,norm_zero,zero_div]
  positivity

theorem visible_eq (H : Subgroup (Gal(Extension K p m / K))) (W : ℕ → ℕ → Set (Place K))
    (b : ℝ) : visible H W b = admitted (cycles H W) b := by
  ext n d
  constructor
  · rintro ⟨P,hP,hp,hb⟩
    exact ⟨_,⟨P,hP,hp,rfl⟩,Nat.gcd_pos_of_pos_right H.index (degree_pos P),hb⟩
  rintro ⟨_,⟨P,hP,hp,rfl⟩,_,hb⟩
  exact ⟨P,hP,hp,hb⟩

theorem arithmetic (hb : 0 < b) (hc : high_capped (cycles H W) b)
    (he : ∀ n d, ∀ P ∈ W n d, Magnitude.active H P →
      Even (Nat.gcd H.index (degree P)) → b^2 ≠ 2^(Nat.gcd H.index (degree P)+1)) :
    (Magnitude.Preserves (places h s t W b) size ↔ Magnitude.Enough (visible H W b)) ∧
    (Magnitude.Preserves (places h s t W b) batchSize ↔ Magnitude.Enough (visible H W b)) := by
  rw [places_eq h s t W hb,visible_eq]
  apply clean hb hc
  rintro n d _ ⟨P,hP,hp,rfl⟩ _
  exact he n d P hP hp

end Coherent.Mixed

end QGCT.Masking
