module

public import QGCT.Quantum.EchoPair

/-!
# Only the designated pair changes on a data flip
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m a b : ℕ} {I P : Type} (g : Node I P ≃ Fin m) (σ : Perm P)
    {x y : I × P → Bool}

open scoped Classical

/-- No raw position responds to two different data coordinates. -/
def Clean {n : ℕ} {J : Type} {f : BooleanFunction n} (T : Test f J) :=
  ∀ k x y i j, T.row (flip x i) k ≠ T.row x k →
    T.row (flip y j) k ≠ T.row y k → i = j

lemma diag_congr (k : Fin (m*m))
    (hl : ∀ i, first g i = k → x i = y i)
    (hr : ∀ i, second g σ i = k → x i = y i) :
    diagonal g σ x k = diagonal g σ y k := by
  have h₁ : take {k} (first g) (positive x) (positive y) = positive y := by
    funext i p
    by_cases h : first g (i,p) = k
    · simp [take,h,positive,hl _ h]
    simp [take,h]
  have h₂ : take {k} (second g σ) (negative x) (negative y) = negative y := by
    funext i p
    by_cases h : second g σ (i,p) = k
    · simp [take,h,negative,hr _ h]
    simp [take,h]
  have h := congrFun (merged g σ {k} (positive x) (negative x) (positive y) (negative y)) k
  rw [h₁,h₂] at h
  simpa [mix,diagonal] using h

lemma diag_moves (k : Fin (m*m)) (i : I × P)
    (hn : diagonal g σ (flip x i) k ≠ diagonal g σ x k) :
    first g i = k ∨ second g σ i = k := by
  by_contra! h
  exact hn (diag_congr g σ k
    (fun j he => flip_other _ (fun e => h.1 (e ▸ he)))
    (fun j he => flip_other _ (fun e => h.2 (e ▸ he))))

lemma paired_clean [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]
    (hσ : σ.IsCycleOn Set.univ) : Clean (paired g σ hσ) := by
  intro k x y i j hi hj
  rcases diag_moves g σ k i hi with h|h <;> rcases diag_moves g σ k j hj with h'|h'
  · exact first_inj g (h.trans h'.symm)
  · exact (apart g σ i j (h.trans h'.symm)).elim
  · exact (apart g σ j i (h'.trans h.symm)).elim
  exact second_inj g σ (h.trans h'.symm)

lemma Clean.raw_load {n : ℕ} {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    (p : Clean T) (k : Fin n) :
    influence (fun x i => T.row x i) k ≤ Fintype.card (J → Bool) := by
  unfold influence
  have h (x) (_ : x ∈ (univ : Finset (J → Bool))) :
      ∑ i, paid (fun x i => T.row x i) x i k ≤ 1 := by
    let S := univ.filter fun i => T.row (flip x i) k ≠ T.row x k
    have hs : S.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      p k x x i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have he : ∑ i, paid (fun x i => T.row x i) x i k = S.card := by
      rw [show S = _ from rfl,card_filter]
      exact sum_congr rfl fun i _ => by simp [paid,ite_not]
    exact he.trans_le hs
  simpa using sum_le_sum h

end QGCT.Quantum.Echo
