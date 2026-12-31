module

public import QGCT.Gap.IsolationErase

/-!
# Tracking binary gates with both normalized arguments

A single semantic signal may have different relevant producers.
Record both arguments to distinguish these while still obtaining
a lower bound on real program deletions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {p : Program signature n k}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

structure Tap (n : ℕ) where
  out : Wire n
  left : Wire n
  right : Wire n

def Tap.reads (t : Tap n) (u : Wire n) := u = t.left ∨ u = t.right

def Tap.valid (t : Tap n) :=
  t.out (ground n) = false ∧ Depends t.out t.left t.right ∧
    Stops t.out t.left ∧ Stops t.out t.right

def tap (o : Op) (v : Fin (signature.Arity o) → Wire n) : Tap n :=
  match o, v with
  | .and, v => ⟨normalize (applyGate .and v),normalize (v 0),normalize (v 1)⟩
  | .or, v => ⟨normalize (applyGate .or v),normalize (v 0),normalize (v 1)⟩
  | .not, v => ⟨normalize (applyGate .not v),normalize (v 0),normalize (v 0)⟩
  | .const _, _ => ⟨fun _ => false,fun _ => false,fun _ => false⟩

def taps : {k : ℕ} → Program signature n k → Finset (Tap n)
  | _, .empty => ∅
  | _, .gate p l =>
    let v := fun i => p.wireFunction interpretation (l.wires i)
    if bcost l.op = 1 then insert (tap l.op v) (taps p) else taps p

variable {o : Op} {v : Fin (signature.Arity o) → Wire n}
  {t : Tap n} {u : Wire n}

theorem valid_tap (h : bcost o = 1) : (tap o v).valid := by
  cases o with
  | const b | not => contradiction
  | and =>
    refine ⟨normalized _,depends_normalize ?_,Stops.normalize ⟨false,?_⟩,
      Stops.normalize ⟨false,?_⟩⟩
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.and hn.1 hn.2)
    all_goals
      intro a b ha hb
      change (v 0 a && v 1 a) = (v 0 b && v 1 b)
      simp [ha,hb]
  | or =>
    refine ⟨normalized _,depends_normalize ?_,Stops.normalize ⟨true,?_⟩,
      Stops.normalize ⟨true,?_⟩⟩
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.or hn.1 hn.2)
    all_goals
      intro a b ha hb
      change (v 0 a || v 1 a) = (v 0 b || v 1 b)
      simp [ha,hb]

theorem valid (h : t ∈ taps p) : t.valid := by
  induction p with
  | empty => exact (notMem_empty _ h).elim
  | gate p l ih =>
    rw [taps] at h
    split at h
    · next he =>
      rcases mem_insert.mp h with rfl|h
      · exact valid_tap he
      exact ih h
    exact ih h

theorem Tap.valid.stops (h : t.valid) (hu : t.reads u) : Stops t.out u := by
  rcases hu with rfl|rfl
  · exact h.2.2.1
  exact h.2.2.2

def Tap.loses (ρ : BitString r → BitString n) (t : Tap n) :=
  t.out ≠ (fun _ => false) ∧ (Flat ρ t.left ∨ Flat ρ t.right)

def losses (ρ : BitString r → BitString n) (p : Program signature n k) :=
  (taps p).filter (Tap.loses ρ)

variable {ρ : BitString r → BitString n}

theorem credit_of_losses (ho : bcost o = 1) (h : (tap o v).loses ρ) :
    credit ρ o v = 1 := by
  unfold credit
  apply ite_eq_left
  cases o with
  | const b | not => contradiction
  | and | or =>
    refine ⟨⟨rfl,Or.inr ?_⟩,fun hs => h.1 (static_normal hs)⟩
    rcases h.2 with hl|hr
    · exact ⟨0,flat_normalize.mp hl⟩
    exact ⟨1,flat_normalize.mp hr⟩

theorem losses_step (ρ : BitString r → BitString n) (p : Program signature n k)
    (l : Line signature n k) :
    (losses ρ (p.gate l)).card ≤ (losses ρ p).card +
      credit ρ l.op (fun i => p.wireFunction interpretation (l.wires i)) := by
  unfold losses
  rw [taps]
  split
  · next he =>
    rw [filter_insert]
    split
    · next h =>
      rw [credit_of_losses he h]
      exact card_insert_le _ _
    exact Nat.le_add_right _ _
  exact Nat.le_add_right _ _

theorem restrict (h : Minor ρ) (p : Program signature n k) :
    ∃ m, ∃ q : Program signature r m,
      (∀ x ∈ available interpretation p, Carry ρ q x) ∧
      m + (losses ρ p).card ≤ k ∧ q.cost bcost + (losses ρ p).card ≤ p.cost bcost ∧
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
    have hr : (losses ρ (p.gate l)).card ≤ (losses ρ p).card + credit ρ l.op v := losses_step ρ p l
    refine ⟨j,w,?_,by omega,by rw [Program.cost_gate]; omega,by rw [Program.cost_gate]; omega⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
    · exact ha
    exact fun he => hw (hq _ hp he)

end QGCT.Gap.PairTests.Isolation.Xor
