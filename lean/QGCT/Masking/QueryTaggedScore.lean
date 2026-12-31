module

public import QGCT.Masking.QueryTaggedVectors

/-!
# Realizing a signed correlation by two sparse experiments

The second experiment applies a fixed Boolean mask between queries.
The mask merely permutes columns. Their difference multiplies the
membership score by the sign of the anchor bit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise
open Cslib.Quantum (ket)
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples Support)
open Coherent.Dense.Quadratic (Sparse)

variable {n k q : ℕ} {p : ℕ → ℕ} {J I : Type} [Fintype J] [Fintype I]
    {δ : ℝ}

theorem sparse_masked {E : Experiment n k} (h : Sparse E q p) (u : BooleanFunction n) :
    Sparse (Free.masked E u) q p := by
  refine ⟨h.1,?_⟩
  change Dense.Quadratic.Intervening (E.around u) (k-1) p
  intro j hj i
  let b := ClassicalPath.update i (u i.1.1)
  have hh := h.2 j hj b
  change Support (E.U j (bitOracle E.Z u (EuclideanSpace.basisFun _ ℂ i))) _
  rw [EuclideanSpace.basisFun_apply,show EuclideanSpace.single i (1:ℂ) = ket i from rfl,
    ClassicalPath.oracle]
  rw [EuclideanSpace.basisFun_apply] at hh
  exact hh

def score (z : J → Tuples n k) (u : I → BooleanFunction n) (hd : 0 < δ)
    (v : BooleanFunction n) :=
  prob (Free.test (fun i => finger z false (u i)) hd) (finger z false v)

def Signed (n k q : ℕ) (P : BooleanFunction n → ℝ) :=
  (∀ v : BooleanFunction n, ∀ b : Bool, P (fun x => b ^^ v x) = P v) ∧
  ∃ E F : Experiment (n+2) (k+1), Sparse E (q+3) (fun _ => 0) ∧
    Sparse F (q+3) (fun _ => 0) ∧
    ∀ f, E.accept f - F.accept f = sign (f (anchor n)) * P (read f)

variable [Nonempty J]

theorem score_hit (z : J → Tuples n k) (u : I → BooleanFunction n) (hd : 0 < δ) (i : I) :
    1-δ ≤ score z u hd (u i) :=
  Free.test_member (fun i => finger z false (u i)) hd i (unit z _)

theorem score_miss (z : J → Tuples n k) (u : I → BooleanFunction n) (hd : 0 < δ)
    (v : BooleanFunction n) : δ * score z u hd v ≤ ∑ i, mean z (u i) v ^ 2 := by
  apply (Free.test_lower _ hd _).trans
  simp [finger_inner,Complex.norm_real,Real.norm_eq_abs]

theorem score_neg (z : J → Tuples n k) (u : I → BooleanFunction n) (hd : 0 < δ)
    (v : BooleanFunction n) :
    prob (Free.test (fun i => finger z false (u i)) hd) (finger z true v) = 0 := by
  apply le_antisymm _ (Free.test_valid _ hd _).1
  apply le_of_mul_le_mul_left _ hd
  apply (Free.test_lower _ hd _).trans
  simp [finger_inner]

theorem signed (z : J → Tuples n k) (u : I → BooleanFunction n) (hd : 0 < δ)
    (hq : Fintype.card J ≤ 2^q) : Signed n k q (score z u hd) := by
  refine ⟨fun v b => prob_flip _ _ _ _,?_⟩
  let w := fun i => finger z false (u i)
  have ht : Fintype.card (Bool × J) ≤ 2^(q+1) := by
    rw [Fintype.card_prod,Fintype.card_bool,pow_succ']
    exact Nat.mul_le_mul_left _ hq
  obtain ⟨E,hs,he⟩ := Dense.Ridge.realizes (masks z) (length z) ht
    (Free.test_symm w hd) (Free.test_valid w hd)
  let r := fun x : BitString (n+2) => !(rest x 0)
  refine ⟨E,Free.masked E r,hs,sparse_masked hs r,fun f => ?_⟩
  have hr : read (combine r f) = read f := by funext x;simp [read,address,r,combine]
  have ha : combine r f (anchor n) = !(f (anchor n)) := by simp [anchor,r,combine]
  rw [Free.masked_eval,he,he,state_eq,state_eq,hr,ha]
  cases f (anchor n) <;> simp [w,score_neg,score,sign]

end Coherent.Tagged

end QGCT.Masking
