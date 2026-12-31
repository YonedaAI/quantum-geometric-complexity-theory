module

public import QGCT.Langlands.ArithmeticRestriction
public import QGCT.Langlands.ArithmeticMask

/-!
# Circuit complexity of induced basis changes

A tensor-row permutation acts on the concatenated bit strings. It can
be restricted to one ordinary input by free wiring. Transport from a
costly predicate to an easy one therefore requires a costly permutation,
even when the induced matrices are conjugate and their Euler factors
agree. Only the direction of transport indicated in the statements is
charged.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix Cslib Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

variable {I : Type*} {n N : ℕ}

/-- Represent the permutation on one bit string. Input and output
coordinates may be ordered independently. -/
def packedPermutation (a b : I × Fin n ≃ Fin N) (π : Equiv.Perm (I → BitString n)) :
    BitString N → BitString N :=
  fun x j => π (fun i l => x (a (i,l))) (b.symm j).1 (b.symm j).2

theorem complexity_constantPart_le (a b : I × Fin n ≃ Fin N)
    (π : Equiv.Perm (I → BitString n)) (i : I) :
    complexity interpretation (constantPart i π) ≤
      complexity interpretation (packedPermutation a b π) := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := packedPermutation a b π)
  let d := (c.mapInputs (fun j => (a.symm j).2)).comapOutputs (fun l => b (i,l))
  have hd : d.Computes interpretation (constantPart i π) := by
    intro x
    rw [show d = _ from rfl, Circuit.eval_comapOutputs, Circuit.eval_mapInputs, hc]
    funext l
    simp [packedPermutation, constantPart]
  exact (complexity_le_of_computes d hd).trans_eq hs

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

/-- Arbitrary tensor-row permutations satisfy the circuit inequality,
regardless of the coset sections used at the two ends. -/
theorem induced_transport_cost {f g : BooleanFunction n}
    (π : Equiv.Perm (Q → BitString n))
    (he : basisPerm ℂ π * s.induce (probeParameter h f) (frob k p m) * (basisPerm ℂ π)⁻¹ =
      t.induce (probeParameter h g) (frob k p m)) (a b : Q × Fin n ≃ Fin N) :
    complexity interpretation (single f) ≤
      complexity interpretation (packedPermutation a b π) + complexity interpretation (single g) := by
  let i : Q := QuotientGroup.mk 1
  have hh : single f = single g ∘ constantPart i π := by
    funext x j
    exact (induced_constantPart h s t π he i x).2
  rw [hh]
  exact (complexity_comp_le _ _).trans
    (Nat.add_le_add_right (complexity_constantPart_le a b π i) _)

/-- A lower bound for every copy-preserving Frobenius conjugator from
`f` to `g`, measured by its unique permutation of tensor rows. -/
def TransportLower (f g : BooleanFunction n) (cost : ℕ) : Prop :=
  ∀ U : GL (Q → BitString n) ℂ, PreservesCopy U.val →
    U * s.induce (probeParameter h f) (frob k p m) * U⁻¹ =
      t.induce (probeParameter h g) (frob k p m) →
    ∃ π : Equiv.Perm (Q → BitString n), U = basisPerm ℂ π ∧
      ∀ N : ℕ, ∀ a b : Q × Fin n ≃ Fin N,
        cost ≤ complexity interpretation (packedPermutation a b π)

theorem transport_lower_of_gap {f g : BooleanFunction n} {low high : ℕ}
    (hf : high ≤ complexity interpretation (single f))
    (hg : complexity interpretation (single g) ≤ low) :
    TransportLower h s t f g (high - low) := by
  intro U hc he
  obtain ⟨π,rfl,_⟩ := (preservesCopy_iff_basisPerm U).mp hc
  refine ⟨π,rfl,fun _ a b => ?_⟩
  have := induced_transport_cost h s t π he a b
  omega

/-- When a pair has the indicated slice data, a transporter in the
charged direction exists for every fixed section. -/
theorem exists_induced_transport {f g : BooleanFunction n} {d : ℕ}
    (hh : InputAgreement h s t f g d) :
    ∃ U : GL (Q → BitString n) ℂ, PreservesCopy U.val ∧ ∀ γ,
      U * s.induce (probeParameter h g) γ * U⁻¹ = s.induce (probeParameter h f) γ := by
  obtain ⟨e,_,he⟩ := hh.involutive h s t ∅ (by simp)
  exact ⟨_,tensor_permutation_preservesCopy _ e,
    fun γ => induced_probe_transport h s e (fun x => (he x).1.symm) γ⟩

/-- A positive lower bound follows as soon as the counting threshold
exceeds the cost of the easy parity. The witness and the lower bound
hold for the same section. -/
theorem many_expensive_induced_transports (hn : 8 ≤ n) (d : ℕ) :
    ∃ f : BooleanFunction (n + (d + 1)), IsBalancedTable f ∧
      complexity interpretation (single f) ≤ 4 * d ∧
      2 ^ (2 ^ n) - 2 ^ (3 * 2 ^ (n - 2)) ≤
        {g : BooleanFunction (n + (d + 1)) | IsBalancedTable g ∧
          2 ^ n / (4 * n) ≤ complexity interpretation (single g) ∧
          MaskArithmeticData h s t f g d ∧
          (∃ U : GL (Q → BitString (n + (d + 1))) ℂ, PreservesCopy U.val ∧ ∀ γ,
            U * s.induce (probeParameter h g) γ * U⁻¹ = s.induce (probeParameter h f) γ) ∧
          TransportLower h s s g f (2 ^ n / (4 * n) - 4 * d)}.ncard := by
  obtain ⟨f,hf,hc,hnc⟩ := many_indistinguishable_induced hn d
  refine ⟨f,hf,hc,hnc.trans (Set.ncard_mono ?_)⟩
  rintro g ⟨hg,hu,hl⟩
  have hh := hu k p m H h s t
  exact ⟨hg, hl, hh, exists_induced_transport h s t hh.global_eq, transport_lower_of_gap h s s hl hc⟩

end QGCT.Langlands.Arithmetic
