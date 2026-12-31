module

public import QGCT.Quantum.ParityGap

/-!
# Half of the entire data grid has wide intervals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m a b k d h : ℕ} (g : Node (Fin a) (Fin b) ≃ Fin m)
    {σ : Perm (Fin b)} (hσ : σ.IsCycleOn Set.univ)

open scoped Classical

lemma many_gaps (hk : 2*(2*k+1) ≤ b) :
    a*b ≤ 2*(univ.filter (gap g k)).card := by
  let F (i : Fin a) := univ.filter fun j : Fin b => gap g k (i,j)
  have hh (i : Fin a) : b ≤ 2*(F i).card := by
    have he : (F i)ᶜ = univ.filter fun j => ¬gap g k (i,j) := by ext; simp [F]
    have hl := narrow_count g k i
    rw [← he,card_compl,Fintype.card_fin] at hl
    omega
  have he : (univ.filter (gap g k)).card = ∑ i, (F i).card := by
    rw [card_filter,Fintype.sum_prod_type]
    simp only [F,card_filter]
  have h := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,← he] at h
  exact h

lemma dimensions (hm : 64 ≤ m) (hd : 88*d ≤ m*m) :
    2*(2*(m/16)+1) ≤ columns m ∧ d ≤ m*(m/16) := by
  refine ⟨by unfold columns rows;omega,?_⟩
  have h₁ : m ≤ 88*(m/16) := by omega
  have h₂ := Nat.mul_le_mul_left m h₁
  linarith only [h₂,hd]

lemma supply (G : Grid m) (hm : 64 ≤ m) (hd : 88*d ≤ m*m) :
    ∃ S : Finset (Labels m), m*m ≤ 44*S.card ∧ ∀ i ∈ S, Wide G.test d i := by
  obtain ⟨h₁,h₂⟩ := dimensions hm hd
  have h₃ := (sizes (m:=m) (by omega)).2.2
  have h₄ := many_gaps G.labeling h₁
  refine ⟨univ.filter (gap G.labeling (m/16)),by omega,?_⟩
  exact fun i hi => wide_of_gap G.labeling G.cyclic (mem_filter.mp hi).2 h₂

end QGCT.Quantum.Parity
