module

public import QGCT.Joint.Incidence

/-!
# Odd-degree Frobenius on the actual witness space and on its simple constituents
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing

/-- The distinguished finite place X of the affine line. -/
def origin (K : Type*) [Field K] : Place K :=
  ⟨Polynomial.X,Polynomial.irreducible_X,Polynomial.monic_X⟩

@[simp] theorem origin_degree (K : Type*) [Field K] : degree (origin K) = 1 :=
  Polynomial.natDegree_X

def atPlace {W : Type*} [Fintype W] [DecidableEq W] (P : Place k) (test : W → Bool) :=
  (verifierParameter k p test (localFrob k p 2 P)).val

theorem odd {W : Type*} [Fintype W] [DecidableEq W] {P : Place k}
    (hP : Odd (degree P)) (test : W → Bool) :
    atPlace k p P test = Phase.matrix test := by
  rw [atPlace,verifierParameter_odd k p test P hP,phaseUnit_val]

theorem even {W : Type*} [Fintype W] [DecidableEq W] {P : Place k}
    (hP : Even (degree P)) (test : W → Bool) :
    atPlace k p P test = 1 := by
  rw [atPlace,verifierParameter_even k p test P hP,Units.val_one]

theorem intertwines (x : BitString n) (hx : f (List.ofFn x) = b) (P : Place k) :
    atPlace k p P (Relay.row n (List.ofFn x)) * incidence f n b =
      incidence f n b * atPlace k p P (phase f n b x) := by
  rcases Nat.even_or_odd (degree P) with he|ho
  · rw [even k p he,even k p he,Matrix.one_mul,Matrix.mul_one]
  rw [odd k p ho,odd k p ho,←agrees x hx,restricts]

theorem identity_iff {P : Place k} (hP : Odd (degree P))
    (x : BitString n) (hx : f (List.ofFn x) = b) :
    atPlace k p P (phase f n b x) = 1 ↔ ∀ w, Relay.row n (List.ofFn x) w = false := by
  rw [odd k p hP,Phase.matrix,←Matrix.diagonal_one,diagonal_eq_diagonal_iff]
  constructor
  · intro he w
    have h := he (sector f b w)
    by_contra hn
    norm_num [phase,sector,replies,hx,Bool.eq_true_of_not_eq_false hn] at h
  intro he i
  obtain ⟨w,rfl⟩ := onto f n b i
  simp [phase,sector,replies,hx,he]

theorem dark_iff {P : Place k} (hP : Odd (degree P)) :
    Dark f n b ↔ ∃ x : BitString n, f (List.ofFn x) = b ∧ atPlace k p P (phase f n b x) = 1 := by
  constructor
  · rintro ⟨x,hx,hf,hd⟩
    obtain ⟨w,rfl⟩ := full_length hx
    exact ⟨w,hf,(identity_iff k p hP w hf).mpr hd⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,List.length_ofFn,hx,(identity_iff k p hP x hx).mp he⟩
end QGCT.Joint
