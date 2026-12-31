module

public import QGCT.Catalog.SATSeed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic

/-!
# Fair-coin addresses indexed by crossing segment

The first address component counts side changes. The second counts
steps since the last change. Each run reads a list of distinct
addresses and starts every fresh segment at offset zero.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Trail

variable {P : MultiTapePTM k Bool Q} {x y z ca cb cc : List Bool}
  {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {e : Bool} {i : Addr} {σ : Addr → Bool}

abbrev move (P : MultiTapePTM k Bool Q) (e : Bool) := (P.withCoin e).toTM

def advance (M : MultiTapeTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) (i : Addr) :=
  if Trail.side p a = Trail.side p (M.step a) then (i.1,i.2+1) else (i.1+1,0)

def route (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (i : Addr) : List Bool → List Addr
  | [] => []
  | e :: l => i :: route P p ((move P e).step a) (advance (move P e) p a i) l

def scan (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x) :
    List Bool → List (WorkOutputSnap k Bool Q)
  | [] => []
  | e :: l => jump (move P e) p a ++ scan P p ((move P e).step a) l

def Match (P : MultiTapePTM k Bool Q) (p : ℕ) (σ : Addr → Bool)
    (a : Cfg k Bool Q x) (i : Addr) (ca : List Bool) :=
  (route P p a i ca).map σ = ca

theorem match_cons : Match P p σ a i (e :: ca) ↔ σ i = e ∧
    Match P p σ ((move P e).step a) (advance (move P e) p a i) ca :=
  List.cons.injEq .. |>.to_iff

theorem route_length (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (i : Addr) (ca : List Bool) : (route P p a i ca).length = ca.length := by
  induction ca generalizing a i with
  | nil => rfl
  | cons e l ih => rw [route,List.length_cons,List.length_cons,ih]

theorem fresh {u : Addr} (hu : u ∈ route P p a i ca) :
    i.1 < u.1 ∨ i.1 = u.1 ∧ i.2 ≤ u.2 := by
  induction ca generalizing a i with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons e l ih =>
    rcases List.mem_cons.mp hu with h|h
    · subst u
      exact Or.inr ⟨rfl,le_rfl⟩
    have hh := ih h
    unfold advance at hh
    split at hh <;> simp only at hh <;> omega

theorem route_nodup (P : MultiTapePTM k Bool Q) (p : ℕ) (a : Cfg k Bool Q x)
    (i : Addr) (ca : List Bool) : (route P p a i ca).Nodup := by
  induction ca generalizing a i with
  | nil => exact List.nodup_nil
  | cons e l ih =>
    rw [route,List.nodup_cons]
    refine ⟨fun h => ?_,ih _ _⟩
    have hh := fresh h
    unfold advance at hh
    split at hh <;> simp only at hh <;> omega

theorem matching (P : MultiTapePTM k Bool Q) (p : ℕ) (σ : Addr → Bool)
    (a : Cfg k Bool Q x) (i : Addr) (t : ℕ) :
    ∃ ca, ca.length = t ∧ Match P p σ a i ca := by
  induction t generalizing a i with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ t ih =>
    obtain ⟨l,h,hm⟩ := ih ((move P (σ i)).step a) (advance (move P (σ i)) p a i)
    exact ⟨σ i :: l,congrArg Nat.succ h,match_cons.mpr ⟨rfl,hm⟩⟩

theorem unique (ha : Match P p σ a i ca) (hb : Match P p σ a i cb)
    (he : ca.length = cb.length) : ca = cb := by
  induction ca generalizing a i cb with
  | nil => cases cb <;> simp_all
  | cons e l ih =>
    cases cb with
    | nil => simp at he
    | cons f u =>
      obtain ⟨ha,hm⟩ := match_cons.mp ha
      obtain ⟨hb,hn⟩ := match_cons.mp hb
      obtain rfl := ha.symm.trans hb
      exact congrArg (e :: ·) (ih hm hn (by simpa using he))


end Coins

end QGCT.Catalog.Split
