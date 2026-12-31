module

public import QGCT.Quadrature.Optimal

/-!
# Realizing the suffix transform as the verifier trace
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

omit [DecidableEq I] in
theorem walsh_xor (g f : I → Bool) (S : Finset I) :
    walsh (fun i => g i ^^ f i) S = walsh g S * walsh f S := by
  simp only [walsh,phaseSign_xor,prod_mul_distrib]

section
variable {J : Type*} [LinearOrder J] [Fintype J]
open Alignment Pairing

def rest (A : Finset J) (i : J) := A.filter fun j => i < j

theorem retained {o : J} {A : Finset J} (ha : A ⊆ rows o) (i : J) (hi : i ∈ A) :
    (fun j => subsetBits A j ^^ reference o (subsetBits A) i j) =
      subsetBits (rest A i) := by
  ext j
  have hio := in_rows.mp (ha hi)
  by_cases hj : j ∈ A <;> simp [reference, subsetBits,rest,hio,hi,hj,← not_le]

theorem rejected {o : J} {A : Finset J} (i : J) (hi : i ∈ rows o \ A) :
    (fun j => subsetBits A j ^^ reference o (subsetBits A) i j) =
      subsetBits (insert i A) := by
  obtain ⟨hio,hia⟩ := mem_sdiff.mp hi
  ext j
  by_cases e : j = i
  · subst j; simp [subsetBits, reference, in_rows.mp hio, hia]
  · simp [subsetBits, reference, in_rows.mp hio, hia,e]

omit [Fintype J] in
theorem tails_eq (m : Finset J → ℂ) (L : List J) (hL : L.Pairwise (· < ·)) :
    tails m L = ∑ i ∈ L.toFinset, m (rest L.toFinset i) := by
  induction L with
  | nil => simp [tails]
  | cons i L ih =>
    rw [List.pairwise_cons] at hL
    have h : i ∉ L.toFinset := fun e => lt_irrefl _ (hL.1 i (List.mem_toFinset.mp e))
    have h₁ : rest (insert i L.toFinset) i = L.toFinset := by
      ext j
      simp only [rest, mem_filter, mem_insert, List.mem_toFinset]
      exact ⟨fun hj => hj.1.resolve_left (ne_of_gt hj.2),fun hj => ⟨.inr hj,hL.1 j hj⟩⟩
    have h₂ (j : J) (hj : j ∈ L.toFinset) :
        rest (insert i L.toFinset) j = rest L.toFinset j := by
      simp [rest,filter_insert,not_lt.mpr (hL.1 j (List.mem_toFinset.mp hj)).le]
    rw [tails, ih hL.2, List.toFinset_cons, sum_insert h, h₁]
    exact congrArg (m L.toFinset + ·) (sum_congr rfl fun j hj => congrArg m (h₂ j hj).symm)

theorem realization (o : J) (L : List J) (hL : L.Pairwise (· < ·))
    (ha : L.toFinset ⊆ rows o) (S : Finset J) :
    tracePair o (subsetBits L.toFinset) S = traceAt (rows o) L S := by
  rw [tracePair, mul_sum,traceAt,expression,tails_eq _ L hL, ← sum_sdiff ha, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [← walsh_xor, retained ha i hi,parity])
    (sum_congr rfl fun i hi => by rw [← walsh_xor, rejected i hi,parity])

end
end QGCT.Quadrature
