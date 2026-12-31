module

public import QGCT.Gap.PromiseCuts

/-!
# Semantic restriction on prescribed rows

Any parametrized set of rows may be used for gate
deletion. The smaller program receives the old input
coordinates, with no cost for a map into the row set.
Each surviving wire is reproduced on the promised rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

variable {ρ : BitString r → BitString r} {σ : BitString r → BitString n}
  {x : Wire n} {Q : Program signature r m} {p : Program signature n k}

def Supply (ρ : BitString r → BitString r) (σ : BitString r → BitString n)
    (Q : Program signature r m) (x : Wire n) :=
  ¬ Flat σ x ∨ Static x →
    ∃ y ∈ available interpretation Q, y ∘ ρ = x ∘ σ

def Pulls (ρ : BitString r → BitString r) (σ : BitString r → BitString n) :=
  ∀ i, Flat σ (source i) ∨ ∃ j, source i ∘ σ = source j ∘ ρ

theorem step (Q : Program signature r m) (o : Op)
    (v : Fin (signature.Arity o) → Wire n) (hv : ∀ i, Supply ρ σ Q (v i)) :
    ∃ j, ∃ W : Program signature r j, available interpretation Q ⊆ available interpretation W ∧
      Supply ρ σ W (applyGate o v) ∧ j + credit σ o v ≤ m + 1 ∧
      W.cost bcost + credit σ o v ≤ Q.cost bcost + bcost o ∧
      W.cost notCost ≤ Q.cost notCost + notCost o := by
  have skip (h : Supply ρ σ Q (applyGate o v)) :
      ∃ j, ∃ W : Program signature r j, available interpretation Q ⊆ available interpretation W ∧
        Supply ρ σ W (applyGate o v) ∧ j + credit σ o v ≤ m + 1 ∧
        W.cost bcost + credit σ o v ≤ Q.cost bcost + bcost o ∧
        W.cost notCost ≤ Q.cost notCost + notCost o :=
    ⟨m,Q,Set.Subset.rfl,h,Nat.add_le_add_left (by unfold credit; split <;> decide) _,
      Nat.add_le_add_left (credit_binary σ o v) _,Nat.le_add_right _ _⟩
  by_cases hs : Static (applyGate o v)
  · obtain ⟨c,ha⟩ := hs
    obtain ⟨w,hw,hc,hb,ht⟩ := append_static Q c
    have he : credit σ o v = 0 := ite_eq_right (fun h => h.2 ⟨c,ha⟩)
    exact ⟨_,w,hw,fun _ => ⟨_,hc,by rw [ha]; rfl⟩,by rw [he],
      by rw [he,hb]; omega,by rw [ht]; omega⟩
  by_cases hf : Flat σ (applyGate o v)
  · exact skip fun h => (h.elim (fun hn => hn hf) hs).elim
  by_cases hh : ∃ i, Flat σ (v i)
  · obtain ⟨i,hi⟩ := (simplify hh).resolve_left hf
    have he : ¬ Flat σ (v i) := fun ha =>
      hf (fun s => (congrFun hi s).trans ((ha s).trans (congrFun hi _).symm))
    obtain ⟨y,hy,hy'⟩ := hv i (Or.inl he)
    exact skip (fun _ => ⟨_,hy,hy'.trans hi.symm⟩)
  choose a ha he using (fun i => hv i (Or.inl fun h => hh ⟨i,h⟩))
  obtain ⟨w,hw,hg,hc⟩ := Slices.Full.append Q o a ha
  have hb : credit σ o v = 0 := ite_eq_right (fun h => h.1.2.elim hf hh)
  have hp : applyGate o v ∘ σ = applyGate o (fun i => v i ∘ σ) := by cases o <;> rfl
  have hq : applyGate o a ∘ ρ = applyGate o (fun i => a i ∘ ρ) := by cases o <;> rfl
  rw [funext he,← hp] at hq
  exact ⟨_,w,hw,fun _ => ⟨_,hg,hq⟩,by rw [hb],by rw [hb,hc]; omega,(hc _).le⟩

theorem restrict (h : Pulls ρ σ) (p : Program signature n k) :
    ∃ j, ∃ Q : Program signature r j,
      (∀ x ∈ available interpretation p, Supply ρ σ Q x) ∧
      j + (Xor.losses σ p).card ≤ k ∧
      Q.cost bcost + (Xor.losses σ p).card ≤ p.cost bcost ∧
      Q.cost notCost ≤ p.cost notCost := by
  induction p with
  | empty =>
    refine ⟨0,.empty,?_,le_rfl,le_rfl,le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i =>
      change Supply ρ σ _ (source i)
      intro hh
      obtain ⟨j,hj⟩ := (h i).resolve_left (hh.resolve_right (primary_varies i))
      exact ⟨source j,⟨.input j,rfl⟩,hj.symm⟩
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    obtain ⟨m,Q,hQ,hb,hc,ht⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨j,W,hW,ha,hm,hc',ht'⟩ := step Q l.op v (fun i => hQ _ ⟨l.wires i,rfl⟩)
    have hr : (Xor.losses σ (p.gate l)).card ≤ (Xor.losses σ p).card + credit σ l.op v :=
      Xor.losses_step σ p l
    refine ⟨j,W,?_,by omega,by rw [Program.cost_gate]; omega,by rw [Program.cost_gate]; omega⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact ha
    intro hf
    obtain ⟨u,hu,he⟩ := hQ _ hp hf
    exact ⟨u,hW hu,he⟩

theorem pulls_pin (ρ : BitString n → BitString n) (c : Bool) : Pulls ρ (pinAt ρ c) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl ((alias_primary ρ).flat c)
  | succ i => exact Or.inr ⟨i,by funext x; simp [source,pinAt,Xor.pin]⟩

end QGCT.Gap.PairTests.Isolation.Promise
