module

public import QGCT.Quantum.SurplusSlots

/-!
# Separating binary and unary single readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

open QGCT.BooleanSemantics

variable {m : ℕ} {G : Circuit signature (m*m) 1}

lemma binary_part (hm : 30 ≤ m) (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hs : 1 < (Bridge.singles G).card) :
    ∃ B ⊆ arcInputs m, (Bridge.singles G).card ≤ B.card+(Bridge.unary G).card ∧
      ∃ F : Readers G B, ∀ i, Bridge.Binary (G.program.lines (F.marker i)).op := by
  classical
  have hS : Bridge.singles G ⊆ arcInputs m := filter_subset _ _
  have hr : Resilient (directedHamiltonian m) (Bridge.singles G) 1 :=
    fun i hi => hamiltonian_resilient (by omega) i (hS hi)
  obtain ⟨R⟩ := readers_exist hc hr hs (fun _ hi => (mem_filter.mp hi).2)
  have hi := R.marker_injective hc hr hs
  let A := univ.filter fun i : ↥(Bridge.singles G) => Bridge.Binary (G.program.lines (R.marker i)).op
  have hsmall (op : Op) (h : ¬Bridge.Binary op) : signature.Arity op < 2 := by
    cases op <;> simp [Bridge.Binary] at h <;> decide +revert
  have h₁ : Aᶜ.image R.marker ⊆ Bridge.unary G := by
    apply image_subset_iff.mpr
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,hsmall _ (fun ht =>
      mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,ht⟩))⟩
  let B := A.image Subtype.val
  have hB : B ⊆ Bridge.singles G := image_subset_iff.mpr fun i _ => i.property
  have hcard : (Bridge.singles G).card ≤ B.card + (Bridge.unary G).card := by
    have hh := card_le_card h₁
    rw [card_image_of_injective _ hi] at hh
    unfold B
    rw [card_image_of_injective _ Subtype.val_injective]
    have he := card_add_card_compl A
    rw [Fintype.card_coe] at he
    omega
  let F : Readers G B := ⟨fun i => R.slot ⟨i.val,hB i.property⟩,
    fun i => R.source _,fun i p h => R.sole ⟨i.val,hB i.property⟩ p h⟩
  have hf (i : ↥B) : Bridge.Binary (G.program.lines (F.marker i)).op := by
    obtain ⟨j,hj,hji⟩ := mem_image.mp i.property
    have h : (⟨i.val,hB i.property⟩ : ↥(Bridge.singles G)) = j := Subtype.ext hji.symm
    change Bridge.Binary (G.program.lines (R.marker _)).op
    rw [h]
    exact (mem_filter.mp hj).2
  exact ⟨B,hB.trans hS,hcard,F,hf⟩

theorem single_bound (hm : 30 ≤ m) (hb : Bridge.minimumOrder 12 ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m))) :
    12*(Bridge.singles G).card ≤ m*m+12*(Bridge.unary G).card ∨
    (3*221184+1)*(m*m) ≤ 221184*G.size := by
  classical
  by_cases hs : 1 < (Bridge.singles G).card
  · obtain ⟨B,hB,hcard,F,hf⟩ := binary_part hm hc hs
    by_cases hd : m*m ≤ 12*B.card
    · exact Or.inr (Bridge.dense (by decide : 0 < 12) hb hc F hB hf hd)
    exact Or.inl (by omega)
  have := Nat.mul_le_mul hm hm
  exact Or.inl (by omega)

theorem Rigid.count {A : Finset (Gain G (arcInputs m))} (f : Rigid A) :
    10*(m*(m-1)) ≤ 3*G.size + 10*(Bridge.singles G).card +
      300*((Bridge.unary G).card+1) + 2120*A.card := by
  have := f.structure_bound
  have := labels_count f.toPack
  omega

end QGCT.Quantum.Surplus
