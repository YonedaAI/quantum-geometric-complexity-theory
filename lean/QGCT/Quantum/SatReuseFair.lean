module

public import QGCT.Quantum.SatReuseCoordinates

/-!
# Exact joint law of a family of shared gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable {J : Type} [Fintype J]

/-- Any distinct coordinates of a permuted word have a flat joint law. -/
lemma uniform_coordinates (σ : Equiv.Perm (BitString n)) (e : J ↪ Fin n) (b : J → Bool) :
    (block (fun x => σ x ∘ e) b).card = 2^(n - Fintype.card J) := by
  let F := fun x => σ x ∘ e
  have he (a : J → Bool) : (block F a).card = (block F b).card := by
    let d := Function.extend e (fun i => a i + b i) (fun _ => false)
    let τ := (σ.trans (shift d)).trans σ.symm
    have ht (x) (i) : F (τ x) i = F x i + (a i + b i) := by
      have hd : d (e i) = a i + b i := e.injective.extend_apply _ _ _
      simp [τ,F,hd]
    refine card_equiv τ fun x => ?_
    rw [mem_block,mem_block]
    constructor
    · intro h
      funext i
      simp [ht,h,Bool.add_eq_xor]
    intro h
    funext i
    have hh := congrFun h i
    rw [ht] at hh
    cases hs : F x i <;> cases ha : a i <;> cases hb : b i <;>
      simp [hs,ha,hb,Bool.add_eq_xor] at hh ⊢
  have hs : (univ : Finset (BitString n)).card = ∑ a, (block F a).card :=
    by
      convert card_eq_sum_card_fiberwise (s:=univ) (f:=F) (t:=univ) (fun _ _ => mem_univ _) using 1
      exact sum_congr rfl fun _ _ => congrArg card (by ext; simp)
  simp only [card_univ,Fintype.card_fin,he,sum_const,smul_eq_mul,Fintype.card_fun,
    Fintype.card_bool] at hs
  have hj : Fintype.card J ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^Fintype.card J)
  rw [← pow_add,Nat.add_sub_of_le hj]
  exact hs.symm

variable (h : 3*m ≤ k)

def positions : (Fin m ⊕ Fin m ⊕ Unit) ↪ Fin (k+1) where
  toFun := Sum.elim (pivot h) (Sum.elim (label h) (fun _ => Fin.last k))
  inj' := by
    rintro (i|i|⟨⟩) (j|j|⟨⟩) hij <;> simp [pivot,label,Fin.ext_iff] at hij ⊢ <;> omega

/-- Even after fixing the tag, the m shared signals and the final
answer are jointly independent unbiased bits. -/
theorem independent (a b : BitString m) (c : Bool) :
    (univ.filter fun x => checks h x = a ∧ tag h x = b ∧ parity (k+1) x = c).card =
      2^(k-2*m) := by
  let z := Sum.elim a (Sum.elim b (fun _ : Unit => c))
  have ht := uniform_coordinates (transform h) (positions h) z
  rw [show Fintype.card (Fin m ⊕ Fin m ⊕ Unit) = m+(m+1) by simp,
    show k+1-(m+(m+1)) = k-2*m by omega] at ht
  refine Eq.trans (congrArg card ?_) ht
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_block]
  constructor
  · rintro ⟨ha,hb,hc⟩
    funext i
    rcases i with i|i|⟨⟩ <;> simp [z,positions,ha,hb,hc]
  intro he
  exact ⟨funext fun i => by simpa [positions,z] using congrFun he (.inl i),
    funext fun i => by simpa [positions,z] using congrFun he (.inr (.inl i)),
    by simpa [positions,z] using congrFun he (.inr (.inr ()))⟩


end QGCT.Quantum.SatReuse
