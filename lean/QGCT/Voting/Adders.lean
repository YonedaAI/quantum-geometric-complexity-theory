module

public import QGCT.Voting.Sources

/-!
# Full adders in the De Morgan basis

A half adder shares the conjunction between the carry and the low bit.
A full adder uses two half adders and one disjunction, for nine gates
in total. Both results remain available to the next stage.
-/

@[expose] public section

namespace QGCT.Voting

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n : ℕ} {S : Pool n} {f g h : BooleanFunction n}

def pairCarry (f g : BooleanFunction n) : BooleanFunction n :=
  fun x => f x && g x

def pairBit (f g : BooleanFunction n) : BooleanFunction n :=
  fun x => (f x || g x) && !(f x && g x)

def carry (f g h : BooleanFunction n) : BooleanFunction n :=
  fun x => pairCarry f g x || pairCarry (pairBit f g) h x

def parity (f g h : BooleanFunction n) : BooleanFunction n :=
  pairBit (pairBit f g) h

theorem adder_identity (f g h : BooleanFunction n) (x : BitString n) :
    (f x).toNat + (g x).toNat + (h x).toNat =
      (parity f g h x).toNat + 2 * (carry f g h x).toNat := by
  simp only [carry, parity, pairBit, pairCarry]
  cases f x <;> cases g x <;> cases h x <;> decide

theorem half_adder (hf : f ∈ S) (hg : g ∈ S) :
    Synthesis interpretation S {pairBit f g, pairCarry f g} 4 := by
  have h₁ : Synthesis interpretation S {pairCarry f g} 1 :=
    (Synthesis.of_mem hf).and (Synthesis.of_mem hg)
  have h₂ : Synthesis interpretation (S ∪ {pairCarry f g}) {pairBit f g} 3 :=
    ((Synthesis.of_mem (Set.mem_union_left _ hf)).or
      (Synthesis.of_mem (Set.mem_union_left _ hg))).and
      (Synthesis.of_mem (Set.mem_union_right _ (show pairCarry f g ∈ ({pairCarry f g} : Pool n)
        from rfl))).not
  exact (h₁.comp h₂).mono Set.Subset.rfl (by simp) le_rfl

theorem full_adder (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S) :
    Synthesis interpretation S {parity f g h, carry f g h} 9 := by
  let A : Pool n := {pairBit f g, pairCarry f g}
  let B : Pool n := {parity f g h, pairCarry (pairBit f g) h}
  have h₁ : Synthesis interpretation S A 4 := half_adder hf hg
  have h₂ : Synthesis interpretation (S ∪ A) B 4 :=
    half_adder (Set.mem_union_right _ (Set.mem_insert _ _)) (Set.mem_union_left _ hh)
  have h₃ : Synthesis interpretation (S ∪ (A ∪ B)) {carry f g h} 1 :=
    (Synthesis.of_mem (show pairCarry f g ∈ S ∪ (A ∪ B) by simp [A])).or
      (Synthesis.of_mem (show pairCarry (pairBit f g) h ∈ S ∪ (A ∪ B) by simp [B]))
  exact ((h₁.comp h₂).comp h₃).mono Set.Subset.rfl
    (by simp [B, Set.insert_subset_iff]) le_rfl

end QGCT.Voting
