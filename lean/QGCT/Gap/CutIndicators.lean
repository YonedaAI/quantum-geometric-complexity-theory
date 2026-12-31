module

public import QGCT.Gap.CutPivot

/-!
# Integral coverage valuations

Each unit test specifies which Boolean wires it accepts. It
contributes one unit precisely when the pool supplies at least
one accepted wire. The number of tests is finite.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

abbrev Check (n : ℕ) := BooleanFunction n → Prop

def mark (Q : Check n) (S : Pool n) : ℕ :=
  if ∃ f ∈ S, Q f then 1 else 0

def SumOf (p : Pool n → ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (Q : Ω → Check n),
    ∀ S, p S = ∑ j, mark (Q j) S

variable {p q : Pool n → ℕ}

theorem SumOf.sum {Ω : Type} [Fintype Ω] (Q : Ω → Check n) :
    SumOf (fun S => ∑ j, mark (Q j) S) := ⟨Ω,_,Q,fun _ => rfl⟩

theorem SumOf.atom (Q : Check n) : SumOf (mark Q) := by
  simpa using SumOf.sum (fun _ : Unit => Q)

theorem SumOf.zero (n : ℕ) : SumOf (fun _ : Pool n => 0) := by
  simpa using SumOf.sum (fun _ : Empty => (fun _ : BooleanFunction n => True))

theorem SumOf.add (hp : SumOf p) (hq : SumOf q) : SumOf (fun S => p S+q S) := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  obtain ⟨Λ,hΛ,L,hL⟩ := hq
  refine ⟨Ω ⊕ Λ,inferInstance,Sum.elim Q L,fun S => ?_⟩
  change p S + q S = _
  rw [Fintype.sum_sum_type,hQ,hL]
  rfl

theorem SumOf.scale (hp : SumOf p) (b : ℕ) : SumOf (fun S => b*p S) := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  refine ⟨Fin b × Ω,inferInstance,fun j => Q j.2,fun S => ?_⟩
  simp [Fintype.sum_prod_type,hQ]

theorem SumOf.transform {p : Pool m → ℕ} (hp : SumOf p) (R : Pool n → Pool m)
    (h : ∀ Q, ∃ P, ∀ S, mark Q (R S) = mark P S) : SumOf (fun S => p (R S)) := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  choose P hP using h
  exact ⟨Ω,hΩ,fun j => P (Q j),fun S => by simp only [hQ,hP]⟩

theorem SumOf.projected {p : Pool m → ℕ} (hp : SumOf p) (ρ : BitString m → BitString n) :
    SumOf (fun S => p (project ρ S)) := by
  apply hp.transform
  intro Q
  refine ⟨fun f => Live ρ f ∧ Q (f ∘ ρ),fun S => ?_⟩
  have hh : (∃ g ∈ project ρ S, Q g) ↔ (∃ f ∈ S, Live ρ f ∧ Q (f ∘ ρ)) := by
    constructor
    · rintro ⟨_,⟨f,hf,hu,rfl⟩,he⟩
      exact ⟨f,hf,hu,he⟩
    rintro ⟨f,hf,hu,he⟩
    exact ⟨_,projection hf hu,he⟩
  by_cases hq : ∃ g ∈ project ρ S, Q g
  · simp only [mark,ite_eq_left hq,ite_eq_left (hh.mp hq)]
  simp only [mark,ite_eq_right hq,ite_eq_right (hh.not.mp hq)]

theorem SumOf.arm (hp : SumOf p) (a : Bool) : SumOf (fun S => p (side a S)) := by
  apply hp.transform
  intro Q
  exact ⟨fun f => Q (cof a f),fun S => by simp [mark,Branch.side]⟩

theorem SumOf.directions (ρ : BitString m → BitString n) : SumOf (fun S => (paid ρ S).card) := by
  let Q : Fin n → Check n := fun i f => Pinned ρ i ∧ Uses f i ∧ Started ρ f i
  refine ⟨Fin n,inferInstance,Q,fun S => ?_⟩
  have hh (i) : (∃ f ∈ S, Q i f) ↔ i ∈ Cut.paid ρ S := by
    rw [mem_paid]
    simp only [Q]
    grind
  simp only [mark,hh]
  simp

theorem mark_mono (Q : Check n) (hs : S ⊆ T) : mark Q S ≤ mark Q T := by
  by_cases h : ∃ f ∈ S, Q f
  · obtain ⟨f,hf,hq⟩ := h
    have hh : ∃ f ∈ T, Q f := ⟨f,hs hf,hq⟩
    simp [mark,hh]
    split <;> decide
  simp [mark,h]

theorem mark_square (Q : Check n) (S T : Pool n) :
    mark Q (S ∪ T) + mark Q (S ∩ T) ≤ mark Q S + mark Q T := by
  have h : (∃ f ∈ S ∪ T, Q f) ↔ (∃ f ∈ S, Q f) ∨ (∃ f ∈ T, Q f) :=
    Set.exists_mem_union
  by_cases he : ∃ f ∈ S, Q f
  · exact Nat.add_le_add (by simp only [mark,h]; simp [he]) (mark_mono _ Set.inter_subset_right)
  rw [add_comm]
  exact Nat.add_le_add (mark_mono _ Set.inter_subset_left) (by simp only [mark,h]; simp [he])

theorem SumOf.mono (hp : SumOf p) : Monotone p := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  intro S T hs
  rw [hQ,hQ]
  exact sum_le_sum (fun _ _ => mark_mono _ hs)

theorem SumOf.square (hp : SumOf p) (S T : Pool n) :
    p (S ∪ T) + p (S ∩ T) ≤ p S + p T := by
  obtain ⟨Ω,hΩ,Q,hQ⟩ := hp
  simp only [hQ,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => mark_square _ _ _)

end QGCT.Gap.Slices.Cut.Cover
