module

public import QGCT.Gap.LiftGraft

/-!
# Reading the two factors of a graft in the shared-gate model

The outer factor is obtained by identifying inputs. For the inner
factor pin all outer coordinates except one and possibly complement
the result. Both restrictions hold for every finite batch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting FourCube

variable {n m : ℕ} {f : BooleanFunction (n+1)} {h : BooleanFunction m}

theorem graft_essential (hf : UsesEveryBit f) (hh : UsesEveryBit h)
    (hm : Monotone h) (hd : SelfDual h) : UsesEveryBit (graft f h) := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    obtain ⟨x,hx⟩ := hf i.succ
    let y : BitString m := fun _ => x 0
    have hh : h y = x 0 := diagonal hm hd _
    have he : Fin.cons (x 0) (lowerBits x) = x := Fin.cons_self_tail x
    refine ⟨Fin.append (lowerBits x) y,?_⟩
    rw [Fin.append_left,← Fin.append_update_left,graft_append,graft_append,hh,Fin.cons_update,he]
    exact hx
  | right i =>
    obtain ⟨x,b,hx⟩ := literal hf
    obtain ⟨y,hy⟩ := hh i
    refine ⟨Fin.append x y,?_⟩
    rw [Fin.append_right,← Fin.append_update_right,graft_append,graft_append,hx,hx]
    cases b <;> simp [hy]

theorem outer_lower (hm : Monotone h) (hd : SelfDual h) (f : BooleanFunction (n+1)) (N : ℕ) :
    batchCost {f} N ≤ batchCost {graft f h} N := by
  have hf : coordinates (duplicate (n := n) m) ⊆ inputs (n+1) := by
    rintro _ ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨i.succ,funext fun x => by simp [duplicate,lowerBits]⟩
    | right i => exact ⟨0,funext fun x => by simp [duplicate]⟩
  have hu := batch_project _ hf (graft f h) N
  have he : graft f h ∘ duplicate m = f := (equivalent f hm hd).second
  rw [he] at hu
  exact hu

theorem inner_lower (hf : UsesEveryBit f) (h : BooleanFunction m) (N : ℕ) :
    batchCost {h} N ≤ batchCost {graft f h} N + 3*N := by
  obtain ⟨x,b,hx⟩ := literal hf
  let φ : BitString m → BitString (n+m) := Fin.append x
  have hs : coordinates φ ⊆ inputs m ∪ constants m := by
    rintro _ ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inr ⟨x i,funext fun z => by simp [φ]⟩
    | right i => exact Or.inl ⟨i,funext fun z => by simp [φ]⟩
  have he : (fun z => (graft f h ∘ φ) z ^^ b) = h := by
    funext z
    simp only [Function.comp_apply,φ,graft_append,hx]
    cases b <;> simp
  have hu := batch_simple _ hs (graft f h) N
  have hv := batch_complement (graft f h ∘ φ) b N
  rw [he] at hv
  omega

theorem graft_upper (f : BooleanFunction (n+1)) (h : BooleanFunction m) (N : ℕ) :
    batchCost {graft f h} N ≤ batchCost {f} N + batchCost {h} N := by
  have hf : coordinates (rear (n := n) (m := m)) ⊆ inputs (n+m) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd n i,rfl⟩
  have hs : coordinates (replace n h) ⊆ inputs (n+m) ∪ {h ∘ rear} := by
    rintro _ ⟨i,rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inr rfl
    | succ i => exact Or.inl ⟨i.castAdd m,funext fun x => by simp [replace,front]⟩
  rw [add_comm (batchCost {f} N)]
  exact (batch_singleton (replace n h) f N).trans
    (Nat.add_le_add_right ((batch_relative hs N).trans (batch_project _ hf h N)) _)


end QGCT.Gap.Slices.Lift
