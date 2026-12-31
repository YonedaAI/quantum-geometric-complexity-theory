module

public import QGCT.Masking.Translation
public import QGCT.Voting.Threshold
public import CslibFrontier.Computability.Circuit.Synthesis

/-!
# Threshold witnesses and their minimum circuit size

The witness bits occupy the last input block. For every threshold
between one and the number of witnesses, the minimum is attained.
Enumerating all witnesses uses one shared pair of Boolean constants
and one circuit per witness, followed by a linear-size threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n b t : ℕ}

def front (n b : ℕ) (x : BitString (n+b)) : BitString n := fun i => x (Fin.castAdd b i)
def back (n b : ℕ) (x : BitString (n+b)) : BitString b := fun i => x (Fin.natAdd n i)

@[simp] theorem front_append (x : BitString n) (w : BitString b) :
    front n b (Fin.append x w) = x := funext fun i => Fin.append_left _ _ i

@[simp] theorem back_append (x : BitString n) (w : BitString b) :
    back n b (Fin.append x w) = w := funext fun i => Fin.append_right _ _ i

@[simp] theorem append_front_back (x : BitString (n+b)) :
    Fin.append (front n b x) (back n b x) = x := Fin.append_castAdd_natAdd

/-- Number of witnesses that accept an input. -/
def votes (n b : ℕ) (v : BooleanFunction (n+b)) (x : BitString n) : ℕ :=
  #{w : BitString b | v (Fin.append x w) = true}

/-- The decision predicate at threshold `t`. -/
def decision (n b t : ℕ) (v : BooleanFunction (n+b)) : BooleanFunction n :=
  fun x => decide (t ≤ votes n b v x)

/-- Minimum verifier size. The value is zero on an infeasible target,
so the specification below either assumes feasibility or a valid threshold. -/
def witnessCost (b t : ℕ) {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {s : ℕ | ∃ v : BooleanFunction (n+b), decision n b t v = f ∧
    complexity interpretation (single v) = s}

theorem witnessCost_le {v : BooleanFunction (n+b)} {f : BooleanFunction n}
    (hv : decision n b t v = f) :
    witnessCost b t f ≤ complexity interpretation (single v) :=
  Nat.sInf_le ⟨v,hv,rfl⟩

theorem witnessCost_attained {f : BooleanFunction n}
    (hv : ∃ v : BooleanFunction (n+b), decision n b t v = f) :
    ∃ v : BooleanFunction (n+b), decision n b t v = f ∧
      complexity interpretation (single v) = witnessCost b t f := by
  obtain ⟨v,hv⟩ := hv
  exact Nat.sInf_mem (s := {s : ℕ | ∃ u : BooleanFunction (n+b), decision n b t u = f ∧
    complexity interpretation (single u) = s}) ⟨_,v,hv,rfl⟩

theorem decision_ignore (ht : 1 ≤ t) (hb : t ≤ 2 ^ b) (f : BooleanFunction n) :
    decision n b t (f ∘ front n b) = f := by
  funext x
  cases hf : f x <;> simp [decision,votes,hf,BitString,hb,Nat.not_le.mpr ht]

theorem witnessCost_spec (ht : 1 ≤ t) (hb : t ≤ 2 ^ b) (f : BooleanFunction n) :
    ∃ v : BooleanFunction (n+b), decision n b t v = f ∧
      complexity interpretation (single v) = witnessCost b t f :=
  witnessCost_attained ⟨_,decision_ignore ht hb f⟩

theorem complexity_select {N : ℕ} (f : BooleanFunction n) (pick : Fin n → Fin N) :
    complexity interpretation (single (fun x : BitString N => f (x ∘ pick))) ≤
      complexity interpretation (single f) := by
  have h := complexity_comp_le (I := interpretation) (fun x : BitString N => x ∘ pick) (single f)
  rw [complexity_wiring, zero_add] at h
  exact h

theorem witnessCost_le_complexity (ht : 1 ≤ t) (hb : t ≤ 2 ^ b) (f : BooleanFunction n) :
    witnessCost b t f ≤ complexity interpretation (single f) :=
  (witnessCost_le (decision_ignore ht hb f)).trans (complexity_select f (Fin.castAdd b))

/-- Cost of direct enumeration with a shared constant pair. -/
def enumerationCost (b s : ℕ) : ℕ := 2 ^ b * s + 9 * (2 ^ b - 1) + 3

theorem complexity_decision (n b t : ℕ) (v : BooleanFunction (n+b)) :
    complexity interpretation (single (decision n b t v)) ≤
      enumerationCost b (complexity interpretation (single v)) := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single v)
  let base : Set (BooleanFunction n) := Set.range (fun z : Bool => fun _ => z)
  have hcst : Synthesis interpretation (inputs n) base 2 := by
    simpa [base] using Synthesis.family (s := inputs n) (fun z : Bool => fun _ => z)
      (fun _ => 1) (fun z => Synthesis.const z)
  let e : BitString b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp [BitString])
  let u (j : Fin (2 ^ b)) (x : BitString n) := v (Fin.append x (e.symm j))
  have hu (j : Fin (2 ^ b)) :
      Synthesis interpretation (inputs n ∪ base) {u j} c.size := by
    let z (i : Fin (n+b)) (x : BitString n) := Fin.append x (e.symm j) i
    have hz (i : Fin (n+b)) : z i ∈ inputs n ∪ base := by
      cases i using Fin.addCases with
      | left i => exact Set.mem_union_left _ ⟨i,funext fun x => (Fin.append_left _ _ _).symm⟩
      | right i => exact Set.mem_union_right _ ⟨e.symm j i,funext fun x => (Fin.append_right _ _ _).symm⟩
    apply (Synthesis.circuit (I := interpretation) c z hz).mono .rfl _ le_rfl
    refine Set.singleton_subset_iff.mpr ⟨0,funext fun x => ?_⟩
    exact congrFun (hc (Fin.append x (e.symm j))) 0
  have hfamily := hcst.trans (Synthesis.family u _ hu)
  have hth := hfamily.trans (Voting.threshold_synthesis t (List.ofFn u)
    (by rw [Voting.wires_ofFn]; exact Set.subset_union_right))
  have he : Voting.threshold t (List.ofFn u) = decision n b t v := by
    funext x
    rw [Voting.threshold,Voting.tally_ofFn,decision,votes]
    congr 2
    exact card_equiv e.symm fun j => by simp [u]
  rw [he, List.length_ofFn,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hs] at hth
  exact hth.complexity_le.trans (by unfold enumerationCost; omega)

theorem complexity_le_witnessCost (ht : 1 ≤ t) (hb : t ≤ 2 ^ b) (f : BooleanFunction n) :
    complexity interpretation (single f) ≤ enumerationCost b (witnessCost b t f) := by
  obtain ⟨v,hv,hc⟩ := witnessCost_spec ht hb f
  rw [← hc,← hv]
  exact complexity_decision n b t v

end QGCT.Masking
