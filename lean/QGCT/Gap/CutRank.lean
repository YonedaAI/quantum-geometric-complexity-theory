module

public import QGCT.Gap.CutCertificate
public import QGCT.LinearRank.Subspaces
public import QGCT.Coverage.Pool

/-!
# Realizing integral coverage tests as linear rank

Attach an independent coordinate to each unit test. Over any
division ring the total span has dimension exactly the number
of tests triggered. The same family gives a legal weighted
test system with unit weights.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

open LinearRank.Subspaces

variable {p : Pool n → ℕ} {Ω : Type} [Fintype Ω]

def unit (Ω : Type) : Coverage.Weights Ω := ⟨fun _ => 1,fun _ => zero_le_one⟩

def pass (Q : Check n) : Pool n := {f | ¬Q f}

theorem cast_mark (Q : Check n) (S : Pool n) :
    (mark Q S:ℝ) = Coverage.ind (¬ S ⊆ pass Q) := by
  have h : ¬ S ⊆ pass Q ↔ ∃ f ∈ S, Q f := by
    simp [Set.not_subset,pass]
  by_cases he : ∃ f ∈ S, Q f
  · simp [mark,he,Coverage.ind,h.mpr he]
  simp [mark,he,Coverage.ind,h.not.mpr he]

theorem SumOf.coverage (hp : SumOf p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (A : Ω → Pool n), ∀ S,
      (p S:ℝ) = Coverage.value (unit Ω) A S := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  exact ⟨Ω,hΩ,fun j => pass (Q j),fun S => by
    simp [Coverage.value,Coverage.Weights.total,unit,hQ,cast_mark]⟩

theorem legal (p : SubmodPrice n b) (hp : SumOf p.value) :
    ∃ (Ω : Type) (_ : Fintype Ω) (A : Ω → Pool n), Coverage.Legal (unit Ω) A b ∧
      ∀ S, (p.value S:ℝ) = Coverage.value (unit Ω) A S := by
  obtain ⟨Ω,hΩ,A,hA⟩ := hp.coverage
  refine ⟨Ω,hΩ,A,Coverage.legal_of_step _ _ (Nat.cast_nonneg _) ?_ ?_
    (fun _ => zero_lt_one),hA⟩
  · rw [← hA,p.free,Nat.cast_zero]
  intro o v
  rw [← hA,← hA]
  exact_mod_cast p.step _ o v (fun i => Set.mem_range_self _)

variable (K : Type*) [DivisionRing K]

def axes (Q : Ω → Check n) (f : BooleanFunction n) : Set (Ω → K) :=
  {v | ∃ j, Q j f ∧ Pi.basisFun K Ω j = v}

def subspaces (Q : Ω → Check n) (f : BooleanFunction n) : Submodule K (Ω → K) :=
  Submodule.span K (axes K Q f)

theorem total_axes (Q : Ω → Check n) (S : Pool n) :
    total (subspaces K Q) S = Submodule.span K
      (Set.range (Pi.basisFun K Ω ∘ (Subtype.val : {j // ∃ f ∈ S, Q j f} → Ω))) := by
  have h : (⋃ f ∈ S, axes K Q f) =
      Set.range (Pi.basisFun K Ω ∘ (Subtype.val : {j // ∃ f ∈ S, Q j f} → Ω)) := by
    ext x
    simp only [Set.mem_iUnion,axes,Set.mem_ofPred_eq,Set.mem_range,Function.comp_apply]
    constructor
    · rintro ⟨f,hf,j,hj,rfl⟩
      exact ⟨⟨j,f,hf,hj⟩,rfl⟩
    rintro ⟨⟨j,f,hf,hj⟩,rfl⟩
    exact ⟨f,hf,j,hj,rfl⟩
  rw [← h]
  simp only [Submodule.span_iUnion,total,subspaces]

theorem dimension (Q : Ω → Check n) (S : Pool n) :
    Module.finrank K (total (subspaces K Q) S) = ∑ j, mark (Q j) S := by
  rw [total_axes,finrank_span_eq_card ((Pi.basisFun K Ω).linearIndependent.comp _
    Subtype.val_injective),Fintype.card_subtype,card_filter]
  rfl

theorem SumOf.linear (hp : SumOf p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (V : BooleanFunction n → Submodule K (Ω → K)),
      ∀ S, Module.finrank K (total V S) = p S := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  exact ⟨Ω,hΩ,subspaces K Q,fun S => (dimension K Q S).trans (hQ S).symm⟩

end QGCT.Gap.Slices.Cut.Cover
