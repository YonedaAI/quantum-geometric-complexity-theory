module

public import QGCT.Quantum.EchoSparse

/-!
# All cyclic row shifts on fixed data positions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m a b : ℕ} {r : ℕ}
    {C : Circuit signature (m*m) 1} (g : Node (Fin a) (Fin b) ≃ Fin m)
    (σ : Perm (Fin b))

open scoped Classical

def move {I P : Type} (τ : Perm I) : Node I P → Node I P
  | .d i => .d (τ i)
  | v => v

def rename {I P : Type} (τ : Perm I) : Perm (Node I P) where
  toFun := move τ
  invFun := move τ.symm
  left_inv v := by cases v <;> simp [move]
  right_inv v := by cases v <;> simp [move]

variable [NeZero a]

def shift (s : Fin a) := (rename (P:=Fin b) (Equiv.addRight s)).trans g

lemma unchanged (s : Fin a) (j : Fin a × Fin b) :
    first (shift g s) j = first g j := rfl

lemma shifted (s : Fin a) (j : Fin a × Fin b) :
    second (shift g s) σ j = second g σ (j.1+s,j.2) := rfl

lemma sweep (j : Fin a × Fin b) :
    Function.Injective (fun s => second (shift g s) σ j) := by
  intro t u he
  simp only [shifted] at he
  exact add_left_cancel (congrArg Prod.fst (second_inj g σ he))

def misses (C : Circuit signature (m*m) 1) (r : ℕ)
    (s : Fin a) (j : Fin a × Fin b) :=
  raw C (second (shift g s) σ j) ∈ (venue C).ball (raw C (first g j)) r

lemma missed (C : Circuit signature (m*m) 1) (r : ℕ) (j : Fin a × Fin b) :
    (univ.filter fun s => misses g σ C r s j).card ≤ 6^r := by
  refine le_trans ?_ ((venue C).card_bound (raw C (first g j)) r)
  exact card_le_card_of_injOn (fun s => raw C (second (shift g s) σ j))
    (fun _ h => (mem_filter.mp h).2) (((raw_inj C).comp (sweep g σ j)).injOn)

theorem many_far (C : Circuit signature (m*m) 1) (r : ℕ) (hr : 2*6^r ≤ a) :
    ∃ s : Fin a, ∃ S : Finset (Fin a × Fin b),
      a*b ≤ 2*S.card ∧ ∀ j ∈ S, ¬misses g σ C r s j := by
  let T (s) := univ.filter fun j => misses g σ C r s j
  have h₁ : ∑ s, (T s).card ≤ (a*b)*6^r := by
    simp only [T,card_filter]
    rw [sum_comm]
    have hs := sum_le_sum (s:=univ) fun j _ => missed g σ C r j
    simpa only [card_filter,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      smul_eq_mul] using hs
  obtain ⟨s,_,hs⟩ := exists_min_image (univ : Finset (Fin a)) (fun s => (T s).card) univ_nonempty
  have h₂ := sum_le_sum hs
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₂
  have ht : 2*(T s).card ≤ a*b := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos a)
    linarith only [h₁,h₂,Nat.mul_le_mul_left (a*b) hr]
  refine ⟨s,(T s)ᶜ,?_,fun j hj h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

end QGCT.Quantum.Echo
