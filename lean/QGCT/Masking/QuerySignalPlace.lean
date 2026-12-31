module

public import QGCT.Masking.QuerySignalWindow

/-!
# Mixed precision at a finite place of a constant field extension
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

theorem place_activation (P : Place K) (hα : 0 < α) (hl : α ≤ 1)
    (ha : 2 ≤ a) (hb : (2:ℝ)^α ≤ b) (he : b < 2)
    (hk : 2^(r+1) ≤ k) (hj : 0 < j)
    (hA : Base A) (hf : BelowFull A) (hd : PolynomiallyBounded D) :
    let C := Cycles.measured h s u P (fun _ => k) a
    let T := Joint.full (once D j) b
    Everywhere α r C ∧ Everywhere α r T ∧
      Classification α A r (pair C T)
        (Odd (degree P / Nat.gcd H.index (degree P)) ∧ Coverage A D) := by
  rw [Cycles.measured_eq _ _ _ _ _ (by linarith : 0<a),window_read]
  exact full_activation _ hα hl ha hb he (Nat.gcd_pos_of_pos_right _ (degree_pos P))
    hk hj hA hf hd

theorem degree_place_exists (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hc : 0 < c) :
    ∃ P : Place K, degree P = c := by
  let : NeZero c := ⟨hc.ne'⟩
  let B := Field.powerBasisOfFiniteOfSeparable K (Extension K p c)
  have hi : IsIntegral K B.gen := IsIntegral.of_finite K _
  refine ⟨⟨minpoly K B.gen,minpoly.irreducible hi,minpoly.monic hi⟩,?_⟩
  exact B.natDegree_minpoly.trans (B.finrank.symm.trans (finrank_extension K p c))

def quadratic_step (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (c : ℕ) [NeZero c] :
    Subgroup (Gal(Extension K p (2*c) / K)) :=
  Subgroup.zpowers (frob K p (2*c) ^ c)

theorem step_card (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (c : ℕ) [NeZero c] :
    Nat.card (quadratic_step K p c) = 2 := by
  rw [quadratic_step,Nat.card_zpowers,orderOf_pow,frob_order,Nat.gcd_eq_right (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (NeZero.pos c)]

theorem step_index (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (c : ℕ) [NeZero c] :
    (quadratic_step K p c).index = c := by
  have hh := index_mul_card K p (2*c) (quadratic_step K p c)
  rw [step_card] at hh
  omega

end Coherent.Quotients.Fusion

end QGCT.Masking
