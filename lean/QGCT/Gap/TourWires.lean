module

public import QGCT.Gap.TourSigns

/-!
# Shared synthesis for antitone outputs of arity at most two

A unary output is a requested negative literal. Precompute
the chosen negative literals once, including those not requested
as outputs. A binary output then costs one or two extra gates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament.Decreasing

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g : BooleanFunction n} {i j : Fin n}

open Slices.Support
variable {a : Bool} {I : Finset (Fin n)}

def unit (p : Prop) := if p then 1 else 0

def Meets (I : Finset (Fin n)) (f : BooleanFunction n) := ∃ i ∈ I, i ∈ support f

def bill (I : Finset (Fin n)) (f : BooleanFunction n) :=
  unit ((support f).card ≠ 1) + unit (Meets I f)

theorem negate_step (I : Finset (Fin n)) (i : Fin n) :
    Synthesis interpretation (sources Iᶜ) {negwire i} (bill I (negwire i)) := by
  have he : Meets I (negwire i) ↔ i ∈ I := by simp [Meets,support_neg]
  by_cases hi : i ∈ I
  · have hu : poolCost {negwire i} ≤ 1 := by
      change (optimalPrice n).value _ ≤ _
      rw [optimalPrice_singleton]
      exact (Arc.Products.input i).not.complexity_le
    simp only [bill,unit,support_neg,card_singleton,ne_eq,not_true_eq_false,ite_false,he,
      ite_eq_left hi,zero_add]
    exact (Voting.pool_synthesis _ _).mono Set.Subset.rfl Set.Subset.rfl hu
  have hm : negwire i ∈ sources Iᶜ := ⟨⟨i,mem_compl.mpr hi⟩,rfl⟩
  exact (Synthesis.of_mem hm).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

theorem atom_pool (a : Bool) (i j : Fin n) : poolCost {atom a i j} ≤ 2 := by
  change (optimalPrice n).value _ ≤ _
  rw [optimalPrice_singleton]
  cases a
  · exact ((Arc.Products.input i).or (Arc.Products.input j)).not.complexity_le
  exact ((Arc.Products.input i).and (Arc.Products.input j)).not.complexity_le

theorem atom_known (a : Bool) (hi : i ∈ I) (hj : j ∈ I) :
    Synthesis interpretation (sources I) {atom a i j} 1 := by
  have hn (k) (hk : k ∈ I) : Synthesis interpretation (sources I) {negwire k} 0 :=
    Synthesis.of_mem ⟨⟨k,hk⟩,rfl⟩
  cases a
  · have he : atom false i j = fun x => negwire i x && negwire j x := by
      funext x; simp [atom,negwire]
    rw [he]
    exact (hn i hi).and (hn j hj)
  have he : atom true i j = fun x => negwire i x || negwire j x := by
    funext x; simp [atom,negwire]
  rw [he]
  exact (hn i hi).or (hn j hj)

theorem atom_step (a : Bool) (i j : Fin n) (I : Finset (Fin n)) :
    Synthesis interpretation (sources Iᶜ) {atom a i j} (bill I (atom a i j)) := by
  by_cases he : i = j
  · subst j
    rw [atom_self]
    exact negate_step _ _
  have hx : (support (atom a i j)).card ≠ 1 := by rw [support_atom,card_pair he]; decide
  by_cases ht : Meets I (atom a i j)
  · have hb : bill I (atom a i j) = 2 := by simp [bill,unit,hx,ht]
    rw [hb]
    exact (Voting.pool_synthesis _ _).mono Set.Subset.rfl Set.Subset.rfl (atom_pool _ _ _)
  have hi : i ∈ Iᶜ := mem_compl.mpr fun h => ht ⟨i,h,by simp [support_atom]⟩
  have hj : j ∈ Iᶜ := mem_compl.mpr fun h => ht ⟨j,h,by simp [support_atom]⟩
  exact (atom_known a hi hj).mono Set.Subset.rfl Set.Subset.rfl (by simp [bill,unit,hx,ht])

theorem Form.step (h : Form f) (I : Finset (Fin n)) :
    Synthesis interpretation (sources Iᶜ) {f} (bill I f) := by
  rcases h with ⟨a,rfl⟩|⟨a,i,j,rfl⟩
  · exact (Synthesis.const a).mono Set.Subset.rfl Set.Subset.rfl
      (by simp [bill,unit,support_const,Meets])
  exact atom_step _ _ _ _

end QGCT.Gap.Library.Tournament.Decreasing
