module

public import QGCT.Cycles.SatAnchorSignal

/-!
# The coefficient identities on individual payloads and witnesses

After fixing all controls, payload moments determine the accepting
multiplicities. Additional witness twists give a pointwise row identity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

open QGCT.Langlands.Arithmetic

variable {m : ℕ}

theorem orthogonal (x y : BitString m) :
    ∑ S : Finset (Fin m), walsh x S * walsh y S = if x = y then (2:ℂ)^m else 0 := by
  have h := walsh_orthogonality x y univ
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  simp only [mem_univ,forall_const,← funext_iff] at h
  exact h

theorem one_input (B : Description) (x : BitString m) (T : Finset (Fin m)) :
    ∑ S : Finset (Fin m), moment B S T * walsh x S =
      (2:ℂ)^m * ∑ w : BitString m, if rows B m x w then walsh w T else 0 := by
  simp only [moment,positives,sum_filter,sum_mul]
  rw [sum_comm,Fintype.sum_prod_type]
  let term (y : BitString m) :=
    ∑ w : BitString m, ∑ S : Finset (Fin m),
      (if rows B m y w then walsh y S * walsh w T else 0) * walsh x S
  change ∑ y, term y = _
  have ht (y : BitString m) :
      term y = (if y = x then (2:ℂ)^m else 0) *
        ∑ w : BitString m, if rows B m y w then walsh w T else 0 := by
    rw [← orthogonal y x,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [sum_mul]
    apply sum_congr rfl
    intro S _
    split <;> ring
  simp [ht]

theorem row_moment (B : Description) (x w : BitString m) :
    ∑ T : Finset (Fin m), (∑ S : Finset (Fin m), moment B S T * walsh x S) * walsh w T =
      if rows B m x w then (2:ℂ)^(2*m) else 0 := by
  simp only [one_input,mul_assoc]
  rw [← mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  have he (v : BitString m) :
      ∑ T : Finset (Fin m), (if rows B m x v then walsh v T else 0) * walsh w T =
        if v = w then (if rows B m x w then (2:ℂ)^m else 0) else 0 := by
    by_cases hv : rows B m x v = true
    · simp only [hv,ite_true,orthogonal]
      split
      · next h => subst v; rw [ite_eq_left hv]
      rfl
    by_cases h : v = w
    · subst v; simp [hv]
    simp [hv,h]
  simp only [he,sum_ite_eq',mem_univ,ite_true]
  split
  · rw [← pow_add,two_mul]
  · ring

theorem total_input (B : Description) (x : BitString m) :
    ∑ S : Finset (Fin m), moment B S ∅ * walsh x S =
      (2:ℂ)^m * (accepted (rows B m) x).card := by
  rw [one_input]
  simp [walsh,accepted]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


def inputGap (B : Description) (x : BitString m) (T : Finset (Fin m)) :=
  ∑ S : Finset (Fin m), gap h s t B univ S T * walsh x S

theorem inputGap_eq (B : Description) (x : BitString m) (T : Finset (Fin m)) :
    inputGap h s t B x T =
      (Nat.card k : ℂ) * (2:ℂ)^(m+1) * ∑ S : Finset (Fin m), moment B S T * walsh x S := by
  rw [inputGap,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [gap_exact,ite_eq_left rfl]
  ring

theorem count_identity (B : Description) (x : BitString m) :
    inputGap h s t B x ∅ =
      (Nat.card k : ℂ) * (2:ℂ)^(2*m+1) * (accepted (rows B m) x).card := by
  rw [inputGap_eq,total_input,show 2*m+1=m+1+m by omega,pow_add]
  ring

theorem row_identity (B : Description) (x w : BitString m) :
    ∑ T : Finset (Fin m), inputGap h s t B x T * walsh w T =
      if rows B m x w then (Nat.card k : ℂ) * (2:ℂ)^(3*m+1) else 0 := by
  simp only [inputGap_eq]
  calc
    _ = (Nat.card k : ℂ) * (2:ℂ)^(m+1) *
        ∑ T : Finset (Fin m), (∑ S : Finset (Fin m), moment B S T * walsh x S) * walsh w T := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T _
      ring
    _ = _ := by
      rw [row_moment,show 3*m+1=m+1+2*m by omega,pow_add]
      split <;> ring

theorem acceptance (hB : B.length = Polynomial.X) (x : List Bool) :
    inputGap h s t B x.get ∅ ≠ 0 ↔ x ∈ B.language := by
  rw [count_identity]
  have he := short_accepts hB x.get
  rw [List.ofFn_get] at he
  have hn : (Nat.card k : ℂ) * (2:ℂ)^(2*x.length+1) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by norm_num)
  rw [mul_ne_zero_iff, and_iff_right hn,Nat.cast_ne_zero,Nat.ne_zero_iff_zero_lt,
    Finset.card_pos,he]
  simp [accepted,Finset.Nonempty]

end Anchor

end PrefixGeometry

end QGCT.Cycles
