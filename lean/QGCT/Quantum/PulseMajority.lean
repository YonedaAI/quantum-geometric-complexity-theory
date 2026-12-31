module

public import QGCT.Quantum.PulseIncidence

/-!
# Simultaneous separation in a majority of parameter choices
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m a b r : ℕ} [NeZero a] {C : Circuit signature (m*m) 1}
    {σ : Perm (Fin b)} {i j : Fin a × Fin b}

open scoped Classical

variable {X Y : Fin a × Fin b → Fin (m*m)}
    {D : Finset (Fin (m*m) × Fin (m*m))}

private lemma majority_aux {n a b d e N : ℕ} (hn : 0 < n)
    (h₁ : n ≤ 2*a) (h₂ : 16*d ≤ n*n) (h₃ : b*n ≤ 4*e) (h₄ : e*a ≤ d*N) :
    2*b ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hn)
  linarith only [Nat.mul_le_mul_left (b*n) h₁,Nat.mul_le_mul_right N h₂,
    Nat.mul_le_mul_right a h₃,h₄]

theorem majority (hb : 2 ≤ b) (hσ : σ.IsCycleOn Set.univ)
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (hd : 16*D.card ≤ (a*b)*(a*b)) :
    ∃ U : Finset (Mode a b), Fintype.card (Mode a b) ≤ 2*U.card ∧
      ∀ u ∈ U, 4*(hits X Y σ D u).card ≤ a*b := by
  let F := univ.filter fun u => a*b < 4*(hits X Y σ D u).card
  have h₁ : a*b ≤ 2*(a*(b-1)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : F.card*(a*b) ≤ 4*(∑ u, (hits X Y σ D u).card) := by
    rw [← smul_eq_mul,← sum_const,mul_sum]
    exact (sum_le_sum (s:=F) fun _ hu => (mem_filter.mp hu).2.le).trans
      (sum_le_sum_of_subset (subset_univ _))
  have h := majority_aux (Nat.mul_pos (NeZero.pos a) (by omega)) h₁ hd h₃
    (total_hits hb hσ hx hy D)
  refine ⟨Fᶜ,by rw [card_compl];omega,?_⟩
  exact fun _ hu => le_of_not_gt fun h => mem_compl.mp hu (mem_filter.mpr ⟨mem_univ _,h⟩)

end QGCT.Quantum.Pulse
