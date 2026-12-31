module

public import QGCT.Quantum.SatCorrelationPairs

/-!
# A check on every odd translation invisible to public controls
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z}
def shift (v : BitString n) : Equiv.Perm (BitString n) where
  toFun x := x + v
  invFun x := x + v
  left_inv x := by funext i; simp [Bool.add_eq_xor]
  right_inv x := by funext i; simp [Bool.add_eq_xor]

@[simp] lemma shift_apply (v x : BitString n) : shift v x = x + v := rfl

def Period (θ : BitString n → I) (v : BitString n) := ∀ x, θ (x+v) = θ x

/-- A hitting set for all odd masks invisible to the side information. -/
def Hits (θ : BitString n → I) (S : Finset (Fin n)) :=
  ∀ v, Period θ v → parity n v = true → ∃ i ∈ S, v i = true

lemma parity_sum (x v : BitString n) : parity n (x+v) = (parity n x ^^ parity n v) :=
  parityOn_add _ _ _

lemma missing {S : Finset (Fin n)} (h : ¬ Hits θ S) :
    ∃ π, Reverses θ (parity n) (fun _ => 1) S π := by
  unfold Hits at h
  push Not at h
  obtain ⟨v,hv,hp,hs⟩ := h
  refine ⟨shift v,hv,fun x i hi => ?_,fun x => ?_,fun _ => rfl⟩
  · simp [Bool.add_eq_xor,show v i = false from by simpa using hs i hi]
  simp [parity_sum,hp]

lemma hidden_of_missed (h : ∀ S : Finset (Fin n), S.card < k → ¬ Hits θ S) :
    Hidden θ (parity n) (fun _ => 1) k := fun S hS => missing (h S hS)

/-- Even an arbitrary public dependence of all unitary matrices and
advice can be included in the degree budget. -/
theorem Covers.hits {b : Budget} (hb : Covers D θ b T) (hg : D.Decides T (parity n)) :
    ∃ S : Finset (Fin n), S.card ≤ b.total T ∧ Hits θ S := by
  by_contra! he
  have hi := hidden_of_missed (k:=b.total T+1) (fun S h => he S (by omega))
  exact Nat.not_succ_le_self _ (hb.required hi hg)

/-- For additive observations, two inputs with equal observations
differ by a period. This includes arbitrary lists of parity checks. -/
def Invariant (θ : BitString n → I) := ∀ x y, θ x = θ y → Period θ (x+y)

def Sufficient (θ : BitString n → I) (S : Finset (Fin n)) :=
  ∀ x y, θ x = θ y → (∀ i ∈ S, x i = y i) → parity n x = parity n y

lemma Hits.sufficient {S : Finset (Fin n)} (ht : Hits θ S) (hi : Invariant θ) :
    Sufficient θ S := by
  intro x y he hs
  by_contra h
  have hp : parity n (x+y) = true := by
    rw [parity_sum]
    cases hx : parity n x <;> cases hy : parity n y <;> simp_all
  obtain ⟨i,hS,hv⟩ := ht _ (hi x y he) hp
  simp [Bool.add_eq_xor,hs i hS] at hv

lemma Sufficient.hits {S : Finset (Fin n)} (hs : Sufficient θ S) : Hits θ S := by
  intro v hv hp
  by_contra! h
  have he : ∀ i ∈ S, ((0:BitString n)+v) i = (0:BitString n) i :=
    fun i hi => by simp [show v i = false from by simpa using h i hi]; rfl
  have hz := hs _ _ (hv 0) he
  rw [parity_sum,hp] at hz
  simp at hz

end QGCT.Quantum.SatCorrelation
