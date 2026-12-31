module

public import QGCT.Quantum.SignalBudget

/-!
# First readers, early second gates and multiply read inputs

U consists of the single-reader inputs. E is a subset for which the
first gate also has a unique reader. D contains the multiply read inputs.
An input in D has no direct incidence at a first or second gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n t l : ℕ} {C : Circuit signature n 1} {U E D : Finset (Fin n)}
  {f : BooleanFunction n}

lemma Readers.raw_arg (F : Readers C U) (i : ↥U) : Wire.input i.val ∈ args C (F.marker i) := by
  have h := slot_in (C := C) (F.slot i)
  rw [F.source i] at h
  exact h

lemma Readers.no_other_input (F : Readers C U)
    (hc : C.Computes interpretation (single f)) (hf : Resilient f U 1)
    (hu : 1 < U.card) (i : ↥U) {j : Fin n}
    (hj : Wire.input j ∈ args C (F.marker i)) : i.val = j := by
  by_contra hne
  obtain ⟨b,hb⟩ := arg_forces hj
  obtain ⟨x,y,hx,hy,hxy,he⟩ := hf.fixed i.property hne b
  obtain ⟨g,hg⟩ := Unbranched.output_gate hc hf hu
  have h : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine Unbranched.unchanged_outside (U := {.input i.val}) (w := .input i.val)
      (Set.mem_singleton _) (fun _ h => Or.inl h) hxy ?_ _ (by rw [hg]; simp)
    intro p hp
    rw [show p.1 = F.marker i from F.sole i p hp]
    exact hb x y hx hy
  rw [hc,hc,single_apply,single_apply] at h
  exact he h

lemma Chains.no_raw (R : Chains C E) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    (i : ↥E) (j : Fin n) : Wire.input j ∉ args C (R.second i) := by
  intro hj
  have hne : i.val ≠ j := by
    intro he
    subst j
    obtain ⟨p,hp,hp'⟩ := slot_of_mem hj
    exact (R.progression i).ne ((R.sole i p hp').symm.trans hp)
  obtain ⟨b,hb⟩ := arg_forces hj
  obtain ⟨x,y,hx,hy,hxy,he⟩ := hf.fixed i.property hne b
  exact R.pass_output hn hc i hxy he (hb x y hx hy)

structure Levels (C : Circuit signature n 1) (E U D : Finset (Fin n)) (t : ℕ) where
  F : Readers C U
  R : Chains C E
  subset : E ⊆ U
  separate : Disjoint D U
  distinct : Disjoint F.marked (R.level t)
  multiple : ∀ i ∈ D, 2 ≤ (readers C (.input i)).card
  fresh : ∀ i ∈ D, Disjoint (readers C (.input i)) (F.marked ∪ R.level t)

namespace Levels

variable (V : Levels C E U D t)

theorem make (F : Readers C U) (R : Chains C E) (hs : E ⊆ U) (hd : Disjoint D U)
    (hm : ∀ i ∈ D, 2 ≤ (readers C (.input i)).card)
    (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f U 1) (hu : 1 < U.card) (t : ℕ) :
    Nonempty (Levels C E U D t) := by
  have he : Resilient f E 1 := fun i hi => hf i (hs hi)
  refine ⟨⟨F,R,hs,hd,?_,hm,?_⟩⟩
  · apply disjoint_left.mpr
    intro g hg hg'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    obtain ⟨j,_,hj⟩ := mem_image.mp hg'
    exact R.no_raw hn hc he j i.val (hj.symm ▸ F.raw_arg i)
  · intro i hi
    apply disjoint_left.mpr
    intro g hg h'
    have ha := (mem_filter.mp hg).2
    rcases mem_union.mp h' with h | h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact disjoint_left.mp hd hi ((F.no_other_input hc hf hu j ha) ▸ j.property)
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact R.no_raw hn hc he j i ha

lemma first_mark (i : ↥E) : V.R.first i ∈ V.F.marked := by
  let j : ↥U := ⟨i.val,V.subset i.property⟩
  have h : V.R.first i = V.F.marker j :=
    V.F.sole j (V.R.slot i) (V.R.source i)
  rw [h]
  exact V.F.marker_mem j

def budget : Budget C where
  special := V.F.marked ∪ V.R.level t
  signals := D.image Wire.input ∪ (V.R.level t).image Wire.gate
  used := by
    intro g hg
    rcases mem_union.mp hg with hg | hg
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      refine ⟨_,V.F.raw_arg i,notMem_union.mpr ⟨?_,?_⟩⟩
      · intro h
        obtain ⟨j,hj,he⟩ := mem_image.mp h
        exact disjoint_right.mp V.separate i.property (Wire.input.inj he ▸ hj)
      · simp
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      refine ⟨_,V.R.second_arg i,notMem_union.mpr ⟨by simp,?_⟩⟩
      intro h
      obtain ⟨g,hg,he⟩ := mem_image.mp h
      exact disjoint_left.mp V.distinct (V.first_mark i) (Wire.gate.inj he ▸ hg)

lemma raw_cost (l : ℕ) {i : Fin n} (hi : i ∈ D) :
    2*l ≤ V.budget.cost l (.input i) := by
  have h (g : Fin C.size) (hg : g ∈ readers C (.input i)) : l ≤ V.budget.price l g := by
    have he : g ∉ V.budget.special := disjoint_left.mp (V.fresh i hi) hg
    rw [Budget.price,ite_eq_right he]
    split <;> omega
  have he := sum_le_sum h
  rw [sum_const,smul_eq_mul] at he
  exact (Nat.mul_le_mul_right _ (V.multiple i hi)).trans he

end Levels
end QGCT.Quantum.Components
