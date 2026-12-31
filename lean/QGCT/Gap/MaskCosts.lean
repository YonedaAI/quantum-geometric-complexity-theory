module

public import QGCT.Gap.MaskRecovery
public import QGCT.Gap.ExactOrTransfer

/-!
# Exact binary overhead of a parity mask

A mask of m fresh bits adds exactly 3m binary gates to any
nonconstant function, also in a joint task with arbitrary
additional old outputs. Ordinary cost increases by between
3m and 4m on the same shared Boolean basis.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem project (p : Program signature n k) :
    ∃ q : Program signature (n+1) k,
      (∀ x ∈ available interpretation p, x ∘ Fin.tail ∈ available interpretation q) ∧
      ∀ w, q.cost w = p.cost w := by
  induction p with
  | empty =>
    refine ⟨.empty,?_,fun _ => rfl⟩
    rintro _ ⟨u,rfl⟩
    cases u with
    | input j => exact ⟨.input j.succ,rfl⟩
    | gate j => exact Fin.elim0 j
  | gate p l ih =>
    obtain ⟨q,hq,hc⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨t,ht,hv,hw⟩ := Slices.Full.append q l.op (fun i => v i ∘ Fin.tail)
      (fun i => hq _ ⟨l.wires i,rfl⟩)
    refine ⟨t,?_,fun w => by rw [hw,hc,Program.cost_gate]⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact hv
    exact ht (hq _ hp)

theorem construct (m : ℕ) {p : Program signature n k} (hp : f ∈ available interpretation p) :
    ∃ q : Program signature (n+m) (k+4*m), maskParity f m ∈ available interpretation q ∧
      (∀ u ∈ available interpretation p, skip u m ∈ available interpretation q) ∧
      q.cost bcost = p.cost bcost + 3*m ∧ q.cost notCost = p.cost notCost + m := by
  induction m with
  | zero => exact ⟨_,hp,fun _ h => h,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨t,ht,hu,hb,hn⟩ := ih
    obtain ⟨s,hs,he⟩ := project t
    obtain ⟨q,hq,hv,hw⟩ := Slices.Full.append_pair s
      (show firstBit (n+m) ∈ available interpretation s from ⟨.input 0,rfl⟩) (hs _ ht)
    rw [Nat.mul_succ 4 m,← Nat.add_assoc k]
    refine ⟨q,hv,fun u h => hq (hs _ (hu u h)),?_,?_⟩
    · rw [hw,he,hb,show Slices.Full.pairPrice bcost = 3 by rfl]
      omega
    rw [hw,he,hn,show Slices.Full.pairPrice notCost = 1 by rfl]
    omega

def pending (f : Wire n) (U : Pool n) (m : ℕ) : Pool (n+m) :=
  insert (maskParity f m) ((fun u => skip u m) '' U)

def Feasible (U : Pool n) (b : ℕ) :=
  ∃ k, ∃ p : Program signature n k, U ⊆ available interpretation p ∧ p.cost bcost ≤ b

theorem feasible (hf : ¬ Static f) (m b : ℕ) (U : Pool n) :
    Feasible (pending f U m) (b+3*m) ↔ Feasible (insert f U) b := by
  constructor
  · rintro ⟨_,p,hp,hb⟩
    obtain ⟨j,q,hq,hu,_,hb',_⟩ := recover hf (hp (Set.mem_insert _ _))
    exact ⟨j,q,Set.insert_subset hq (fun u h => hu _ (hp (Or.inr ⟨u,h,rfl⟩))),by omega⟩
  rintro ⟨_,p,hp,hb⟩
  obtain ⟨q,hq,hu,he,_⟩ := construct m (hp (Set.mem_insert _ _))
  refine ⟨_,q,Set.insert_subset hq ?_,by omega⟩
  rintro _ ⟨u,h,rfl⟩
  exact hu _ (hp (Or.inr h))

theorem binary (hf : ¬ Static f) (m : ℕ) :
    binarySize (maskParity f m) = binarySize f + 3*m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨_,p,hp,hb⟩ := optimum f
    obtain ⟨q,hq,_,he,_⟩ := construct m hp
    exact (binary_le hq).trans (by rw [he,hb])
  obtain ⟨_,p,hp,hb⟩ := optimum (maskParity f m)
  obtain ⟨_,q,hq,_,_,he,_⟩ := recover hf hp
  have := binary_le hq
  omega

theorem joint (hf : ¬ Static f) (m : ℕ) (U : Pool n) :
    poolCost (insert f U) + 3*m ≤ poolCost (pending f U m) ∧
    poolCost (pending f U m) ≤ poolCost (insert f U) + 4*m := by
  constructor
  · obtain ⟨p,hp⟩ := poolCost_spec (pending f U m)
    obtain ⟨j,q,hq,hu,hj,_⟩ := recover hf (hp (Set.mem_insert _ _))
    have hsub : insert f U ⊆ available interpretation q :=
      Set.insert_subset hq (fun u h => hu _ (hp (Or.inr ⟨u,h,rfl⟩)))
    exact (Nat.add_le_add_right (poolCost_le q hsub) _).trans hj
  obtain ⟨p,hp⟩ := poolCost_spec (insert f U)
  obtain ⟨q,hq,hu,_⟩ := construct m (hp (Set.mem_insert _ _))
  apply poolCost_le q
  apply Set.insert_subset hq
  rintro _ ⟨u,h,rfl⟩
  exact hu _ (hp (Or.inr h))

theorem ordinary (hf : ¬ Static f) (m : ℕ) :
    poolCost {f} + 3*m ≤ poolCost {maskParity f m} ∧
    poolCost {maskParity f m} ≤ poolCost {f} + 4*m := by
  simpa [pending] using joint hf m ∅


variable {α β : ℝ}

theorem weighted_bounds (ha : 0 ≤ α) (hb : 0 ≤ β) (hf : ¬ Static f) (m : ℕ) :
    weighted α β f + 3*(m:ℝ)*α ≤ weighted α β (maskParity f m) + max (β-α) 0 ∧
    weighted α β (maskParity f m) ≤ weighted α β f + (m:ℝ)*(3*α+β) := by
  constructor
  · rw [← sub_le_iff_le_add]
    apply le_weighted
    intro k p hp
    obtain ⟨_,q,hq,_,_,hc,hs,ht⟩ := recover hf hp
    have hq' := weighted_le ha hb hq
    unfold amount at hq' ⊢
    have h₁ : (q.cost bcost:ℝ) + 3*m ≤ p.cost bcost := by exact_mod_cast hc
    have h₂ : (q.cost bcost:ℝ) + q.cost notCost + 3*m ≤
        (p.cost bcost:ℝ) + p.cost notCost := by exact_mod_cast hs
    have h₃ : (q.cost notCost:ℝ) ≤ p.cost notCost + (1:ℝ) := by exact_mod_cast ht
    rcases le_total β α with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith only [hq',mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left h₂ hb]
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [hq',mul_le_mul_of_nonneg_left h₂ ha,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h)]
  rw [← sub_le_iff_le_add]
  apply le_weighted
  intro k p hp
  obtain ⟨q,hq,_,hc,ht⟩ := construct m hp
  have hh := weighted_le ha hb hq
  unfold amount at hh ⊢
  rw [hc,ht] at hh
  push_cast at hh
  linarith only [hh]

end QGCT.Gap.PairTests.Isolation.Xor
