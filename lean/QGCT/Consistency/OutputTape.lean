module

public import QGCT.Consistency.MessageRecord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace

/-!
# The tape records are valid on all halting CSLib traces

The interval argument used by CSLib Frontier's snapshotFits_runFrom
applies unchanged to the work tapes. The flag stored at a crossing
is a bit of the global output cursor code.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {out : Word}

theorem fits (H : M.ComputesInTimeAndSpace x out T S) (u : ℕ) (a : Bool) :
    SnapshotFits (min S (k*(T+1))) (flagged (M.runFrom (M.initCfg x) u).workOutputSnap a) := by
  constructor
  · cases a <;> simp [flagged]
  choose L R hr using fun i : Fin k => exists_visitedByTapeHead_eq_Icc (tm := M) (M.initCfg x) u i
  have hb (t : ℕ) (ht : t ≤ u) (i : Fin k) :
      L i ≤ (M.runFrom (M.initCfg x) t).workTapePos i ∧
        (M.runFrom (M.initCfg x) t).workTapePos i ≤ R i := by
    apply mem_Icc.mp
    rw [← hr i]
    exact MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨t,ht,rfl⟩
  have hz (i : Fin k) : L i ≤ 0 ∧ 0 ≤ R i := hb 0 (Nat.zero_le _) i
  refine ⟨fun i => (-L i).toNat,fun i => (R i).toNat,?_,?_,?_⟩
  · apply le_trans _ (space_le_of_runsInSpace (runsInSpace_effective M H).1 u)
    apply sum_le_sum
    intro i _
    rw [MultiTapeNTM.RunPath.spaceUsedByTape,hr,Int.card_Icc]
    have := hz i
    dsimp only
    omega
  · intro i
    have := hb u le_rfl i
    dsimp only [flagged,Cfg.workOutputSnap]
    omega
  intro i z h
  apply workTapes_runFrom_eq_of_notMem_visitedByTapeHead
  rw [hr,mem_Icc]
  dsimp only at h
  omega

theorem longer (M : MultiTapeTM k Bool Q) (x : Word) {u v : ℕ} (h : u ≤ v) :
    (M.runFrom (M.initCfg x) u).output.length ≤ (M.runFrom (M.initCfg x) v).output.length := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨w,he,_⟩ := M.exists_output_suffix (M.runFrom (M.initCfg x) u) s
  rw [runFrom_add,he,List.length_append]
  exact Nat.le_add_right _ _

def shots (M : MultiTapeTM k Bool Q) (x : Word) (T p : ℕ) :
    Fin (crossingCount M x T p) → WorkOutputSnap k Bool Q :=
  fun i => (M.runFrom (M.initCfg x) ((crossingTimes M x T p).get i + 1)).workOutputSnap

theorem shots_eq (M : MultiTapeTM k Bool Q) (x : Word) (T p : ℕ) :
    List.ofFn (shots M x T p) = crossingSeq M x T p := by
  change List.ofFn ((fun u => (M.runFrom (M.initCfg x) (u+1)).workOutputSnap) ∘
    (crossingTimes M x T p).get) = _
  rw [← List.map_ofFn,List.ofFn_get]
  rfl

theorem valid (H : M.ComputesInTimeAndSpace x out T S) (hl : out.length ≤ K) (p : ℕ) :
    Valid (shots M x T p) out K (min S (k*(T+1))) := by
  refine ⟨?_,fun i => H.output_runFrom_prefix _,hl,fun i a => fits H _ a⟩
  have hs : StrictMono (crossingTimes M x T p).get :=
    fun i j hij => List.pairwise_iff_get.mp
      (List.Pairwise.filter (isCrossingTrans M x p) List.pairwise_lt_range) i j hij
  exact fun i j hij => longer M x (Nat.add_le_add_right (hs.monotone hij) _)

end QGCT.Consistency.Messages
