module

public import QGCT.Quantum.ProbeHamiltonian
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Cubic aggregate demand and the cost of reuse

For three groups of t vertices, there are t disjoint probes reading
tables of at least t² bits each. If the size is linear in the m²
original inputs, quadratically many gates must be irreducible for a
linear number of probes. Quadratically many repeated reads must also
come from gates live for a linear number of probes. With no reuse of
gate outputs, size itself must be cubic in t.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot

variable {m t : ℕ} {σ : Signature} {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

/-- Leave any surplus vertices in the second cycle. -/
structure Split (m t : ℕ) where
  A : Finset (Fin m)
  B : Finset (Fin m)
  D : Finset (Fin m)
  first : A.card = t
  second : t ≤ B.card
  third : D.card = t
  diagram : Layout A B D

theorem split_exists (hm : 3*t ≤ m) : Nonempty (Split m t) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin m)).card by simp; omega)
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq
    (show t ≤ Aᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  let B := (A ∪ D)ᶜ
  have had : Disjoint A D := disjoint_right.mpr (fun _ hi => mem_compl.mp (hd hi))
  have hab : Disjoint A B := disjoint_left.mpr (fun _ hi h =>
    mem_compl.mp h (mem_union_left _ hi))
  have hbd : Disjoint B D := disjoint_left.mpr (fun _ h hi =>
    mem_compl.mp h (mem_union_right _ hi))
  have hall : A ∪ B ∪ D = univ := by
    rw [union_right_comm]
    exact union_compl _
  have hb : t ≤ B.card := by
    rw [show B = (A ∪ D)ᶜ from rfl,card_compl,Fintype.card_fin,card_union_of_disjoint had]
    omega
  obtain ⟨L⟩ := layout_exists hab had hbd hall
  exact ⟨⟨A,B,D,ha,hb,hc,L⟩⟩

namespace Split

open IndexProbe

variable (X : Split m t)

lemma nonempty (ht : 1 ≤ t) : Nonempty (↥X.A × ↥X.B) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.A.card by rw [X.first]; omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < X.B.card from ht.trans X.second)
  exact ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩

theorem aggregate (ht : 1 ≤ t) (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) :
    t ^ 3 ≤ 4 * (∑ g, multiplicity C I X.diagram.probes g) + 2 * t := by
  have : Nonempty (↥X.A × ↥X.B) := X.nonempty ht
  have h := IndexProbe.aggregate C I X.diagram.probes hc X.diagram.reads hr
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    X.first,X.third] at h
  rw [pow_succ,pow_two,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left t (Nat.mul_le_mul_left t X.second)).trans h

theorem reuse_tradeoff (ht : 1 ≤ t) (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) {r : ℕ} (hr' : 1 ≤ r) :
    t ^ 3 ≤ 8 * C.size * r + 4 * t * wideReuse C I X.diagram.probes r + 2 * t := by
  have : Nonempty (↥X.A × ↥X.B) := X.nonempty ht
  have h := wide_reuse_bound C I X.diagram.probes X.diagram.disjoint hr hr'
  rw [Fintype.card_coe,X.third] at h
  linarith only [X.aggregate ht hc hr,h]

/-- In every sufficiently small circuit, both distinct irreducible
gates and repeated uses of live gates must be widely distributed. -/
theorem forced_sharing (ht : 1 ≤ t) (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2) {r : ℕ} (hr' : 1 ≤ r)
    (hs : 16 * C.size * r ≤ t ^ 3) :
    t ^ 2 ≤ 8 * (wideMerges C I X.diagram.probes r).card + 4 ∧
    t ^ 2 ≤ 8 * wideReuse C I X.diagram.probes r + 4 := by
  have h := wide_merges_bound C I X.diagram.probes r
  rw [Fintype.card_coe,X.third] at h
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    linarith only [X.aggregate ht hc hr,h,hs,Nat.zero_le (C.size * r)]
  · apply le_of_mul_le_mul_left _ (show 0 < t from ht)
    linarith only [X.reuse_tradeoff ht hc hr hr',hs]

end Split
end QGCT.Quantum.Pivot

namespace QGCT.Quantum

open Cslib.Circuits.Boolean

variable {m t : ℕ} {σ : Signature} {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

/-- With no sharing after the input layer, even arbitrary binary Boolean
gates require cubic size in t. Inputs themselves may be read freely. -/
theorem hamiltonian_formula_size (ht : 1 ≤ t) (hm : 3*t ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m)))
    (hr : ∀ g, σ.Arity (C.program.lines g).op ≤ 2)
    (hu : ∀ g, C.outDeg (.gate g) ≤ 1) :
    t ^ 3 ≤ 8 * C.size + 2 * t := by
  obtain ⟨X⟩ := Pivot.split_exists hm
  have hw : IndexProbe.wideReuse C I X.diagram.probes 1 = 0 :=
    sum_eq_zero fun g _ => Nat.sub_eq_zero_of_le (hu g)
  simpa [hw] using X.reuse_tradeoff ht hc hr (le_refl 1)

theorem deMorgan_arities {n : ℕ} (C : Circuit signature n 1) :
    ∀ g, signature.Arity (C.program.lines g).op ≤ 2 := by
  intro g
  generalize (C.program.lines g).op = op
  cases op <;> simp

end QGCT.Quantum
