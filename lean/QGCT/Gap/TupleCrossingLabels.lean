module

public import QGCT.Gap.TupleCrossingExchange

/-!
# Counting shared and remaining labels once per copy
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def atom (v : BitString n) : BooleanFunction n := fun x => decide (x=v)

def labels (I : Set (BitString n)) : Pool n := atom '' I

def initial (P : Plan g G) (d : ℕ) := {v : BitString (arity g d) | mode P v = none}

def joint (P : Plan g G) (s : Bool) (d : ℕ) := bank P s d ∪ labels (initial P d)

theorem split (I : Set (BitString n)) : labels I ∪ labels Iᶜ = library n := by
  rw [labels,labels,← Set.image_union,Set.union_compl_self,Set.image_univ]
  rfl

theorem total (I : Set (BitString n)) : I.ncard + Iᶜ.ncard = 2^n := by
  rw [Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card,rows]

theorem labels_cost (I : Set (BitString n))
    (h : ∀ v ∈ I, Synthesis interpretation S {atom v} 1) :
    Synthesis interpretation S (labels I) I.ncard := by
  have hh := Synthesis.family (fun v : I => atom v.val)
    (fun _ => 1) (fun v => h v.val v.property)
  have he : Set.range (fun v : I => atom v.val) = labels I := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨_,v.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [he,sum_const,card_univ,smul_eq_mul,mul_one,← Nat.card_eq_fintype_card] at hh
  simpa only [Nat.card_coe_set_eq] using hh

theorem joint_cost (P : Plan g G) (s : Bool) (d : ℕ) :
    poolCost (joint P s d) ≤ bankFee g G d + (initial P d).ncard := by
  apply cost_from_inputs
  apply (bank_cost P s d).comp
  apply labels_cost
  intro v hv
  unfold atom
  rw [shared s (show mode P v = none from hv)]
  exact (Synthesis.of_mem (Or.inr (endpoint_in P s v false))).and
    (Synthesis.of_mem (Or.inr (endpoint_in P s v true)))

theorem direct (P : Plan g G) (d : ℕ) :
    ∀ f ∈ labels (initial P d)ᶜ, Probe.Direct (joint P false d ∪ joint P true d) f := by
  rintro _ ⟨v,hv,rfl⟩
  have he : mode P v ≠ none := hv
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp he
  let U := joint P false d ∪ joint P true d
  have hu (s b) : endpoint P s v b ∈ U := by
    cases s
    · exact Or.inl (Or.inl (endpoint_in _ _ _ _))
    exact Or.inr (Or.inl (endpoint_in _ _ _ _))
  let w := ![endpoint P (b ^^ false) v false,endpoint P (b ^^ true) v true]
  refine ⟨.and,w,?_,(cross hb).symm⟩
  intro i
  fin_cases i <;> exact hu _ _

end Crossing

end Cells

end QGCT.Gap.Tuple