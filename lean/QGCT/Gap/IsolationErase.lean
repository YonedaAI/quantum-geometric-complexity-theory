module

public import QGCT.Gap.IsolationSimplify

/-!
# Compiling a smaller program after restriction

Retain every originally constant signal and every
signal whose restriction is nonconstant. Count the
ordinary program length, binary cost, and number of
negations simultaneously.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {ρ : BitString r → BitString n} {S T : Pool n} {Z : Finset (Wire n)}
  {f x y z : Wire n} {p : Program signature n k}

variable {o : Op} {v : Fin (signature.Arity o) → Wire n} {u : Wire r}

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def Carry (ρ : BitString r → BitString n) (q : Program signature r m) (x : Wire n) :=
  ¬ Flat ρ x ∨ Static x → x ∘ ρ ∈ available interpretation q

theorem append_static (q : Program signature r m) (c : Bool) :
    ∃ w : Program signature r (m+1), available interpretation q ⊆ available interpretation w ∧
      (fun _ => c) ∈ available interpretation w ∧ w.cost bcost = q.cost bcost ∧
      w.cost notCost = q.cost notCost := by
  obtain ⟨w,hw,ha,hc⟩ := Slices.Full.append q (.const c) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  exact ⟨w,hw,ha,hc _,hc _⟩

theorem carry_step (q : Program signature r m) (o : Op)
    (v : Fin (signature.Arity o) → Wire n) (hv : ∀ i, Carry ρ q (v i)) :
    ∃ j, ∃ w : Program signature r j, available interpretation q ⊆ available interpretation w ∧
      Carry ρ w (applyGate o v) ∧ j + credit ρ o v ≤ m + 1 ∧
      w.cost bcost + credit ρ o v ≤ q.cost bcost + bcost o ∧
      w.cost notCost ≤ q.cost notCost + notCost o := by
  have skip (h : Carry ρ q (applyGate o v)) :
      ∃ j, ∃ w : Program signature r j, available interpretation q ⊆ available interpretation w ∧
        Carry ρ w (applyGate o v) ∧ j + credit ρ o v ≤ m + 1 ∧
        w.cost bcost + credit ρ o v ≤ q.cost bcost + bcost o ∧
        w.cost notCost ≤ q.cost notCost + notCost o := by
    exact ⟨m,q,Set.Subset.rfl,h,Nat.add_le_add_left (by unfold credit; split <;> decide) _,
      Nat.add_le_add_left (credit_binary ρ o v) _,Nat.le_add_right _ _⟩
  by_cases hs : Static (applyGate o v)
  · obtain ⟨c,ha⟩ := hs
    obtain ⟨w,hw,hc,hb,ht⟩ := append_static q c
    have he : credit ρ o v = 0 := ite_eq_right (fun h => h.2 ⟨c,ha⟩)
    exact ⟨_,w,hw,by intro _; rw [ha]; exact hc,by rw [he],
      by rw [he,hb]; omega,by rw [ht]; omega⟩
  by_cases hf : Flat ρ (applyGate o v)
  · exact skip fun h => (h.elim (fun hn => hn hf) hs).elim
  by_cases hh : ∃ i, Flat ρ (v i)
  · obtain ⟨i,hi⟩ := (simplify hh).resolve_left hf
    have he : ¬ Flat ρ (v i) := fun ha =>
      hf (fun s => (congrFun hi s).trans ((ha s).trans (congrFun hi _).symm))
    exact skip (fun _ => hi.symm ▸ hv i (Or.inl he))
  have ha : ∀ i, v i ∘ ρ ∈ available interpretation q :=
    fun i => hv i (Or.inl fun h => hh ⟨i,h⟩)
  obtain ⟨w,hw,hg,hc⟩ := Slices.Full.append q o (fun i => v i ∘ ρ) ha
  have he : credit ρ o v = 0 := ite_eq_right (fun h => h.1.2.elim hf hh)
  have hp : applyGate o v ∘ ρ = applyGate o (fun i => v i ∘ ρ) := by cases o <;> rfl
  exact ⟨_,w,hw,fun _ => hp.symm ▸ hg,by rw [he],by rw [he,hc]; omega,(hc _).le⟩

def Minor (ρ : BitString r → BitString n) :=
  ∀ i, Flat ρ (source i) ∨ ∃ j, source i ∘ ρ = source j

theorem primary_varies (i : Fin n) : ¬ Static (source i) := by
  rintro ⟨c,hc⟩
  have he := congrFun hc (ground n)
  have hh := congrFun hc (point i)
  simp [source,point,ground] at he hh
  exact Bool.noConfusion (he.symm.trans hh)

theorem restrict_program (h : Minor ρ) (p : Program signature n k) :
    ∃ m, ∃ q : Program signature r m,
      (∀ x ∈ available interpretation p, Carry ρ q x) ∧
      m + refund ρ p ≤ k ∧ q.cost bcost + refund ρ p ≤ p.cost bcost ∧
      q.cost notCost ≤ p.cost notCost := by
  induction p with
  | empty =>
    refine ⟨0,.empty,?_,le_rfl,le_rfl,le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i =>
      change Carry ρ _ (source i)
      intro hh
      obtain ⟨j,hj⟩ := (h i).resolve_left (hh.resolve_right (primary_varies i))
      exact ⟨.input j,hj.symm⟩
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    obtain ⟨m,q,hq,hb,hc,ht⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨j,w,hw,ha,hm,hc',ht'⟩ := carry_step q l.op v (fun i => hq _ ⟨l.wires i,rfl⟩)
    have hr : refund ρ (p.gate l) ≤ refund ρ p + credit ρ l.op v := refund_step ρ p l
    refine ⟨j,w,?_,by omega,by rw [Program.cost_gate]; omega,by rw [Program.cost_gate]; omega⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact ha
    exact fun he => hw (hq _ hp he)

variable {e : Vertex ⊕ Fin r ≃ Fin n}

theorem minor (e : Vertex ⊕ Fin r ≃ Fin n) : Minor (install e (ground 7)) := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact Or.inl (by intro a; simp [source])
  | inr j => exact Or.inr ⟨j,by funext a; simp [source]⟩

/-- The other outputs of the original program are arbitrary.
One fixed restriction preserves all the indicated signals at once. -/
theorem erase_ten (hf : Independent e f) (hp : f ∈ available interpretation p) :
    ∃ m, ∃ q : Program signature r m,
      (∀ x ∈ available interpretation p, Carry (install e (ground 7)) q x) ∧
      m + 10 ≤ k ∧ q.cost bcost + 10 ≤ p.cost bcost ∧
      q.cost notCost ≤ p.cost notCost := by
  obtain ⟨m,q,hq,hb,hc,ht⟩ := restrict_program (minor e) p
  have hd : 10 ≤ refund (install e (ground 7)) p := ten_drops hf hp
  exact ⟨m,q,hq,by omega,by omega,ht⟩

end QGCT.Gap.PairTests.Isolation
