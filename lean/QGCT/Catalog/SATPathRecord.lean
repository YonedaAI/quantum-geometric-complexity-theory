module

public import QGCT.Catalog.SATPathStep

/-!
# A transcript for each actual accepting path

Every record comes from a configuration visited on the specified
branch. The spatial estimate can thus be imposed on just one chosen
accepting path per tested input.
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

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

open MultiTapeNTM.RunPath

theorem in_cons (π : N.RunPath x) (h : N.Step a π.head) (ha : a' ∈ π) :
    a' ∈ π.cons a h := by
  obtain ⟨i,rfl⟩ := RelSeries.mem_def.mp ha
  exact RelSeries.mem_def.mpr ⟨_,RelSeries.append_apply_right
    (RelSeries.singleton (N.stepRel x) a) π h i⟩

theorem realize (π : N.RunPath x) (hh : π.last.Halted) (ho : π.last.output = [true]) :
    ∃ l, Branch N π.head l ∧ l.length = π.length ∧
      ∀ p w, w ∈ scan p π.head l → ∃ a ∈ π, w = a.workOutputSnap := by
  induction π using RelSeries.inductionOn with
  | singleton a => exact ⟨[],⟨hh,ho⟩,rfl,fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons π a h ih =>
    rw [RelSeries.last_cons] at hh ho
    obtain ⟨l,hl,he,hm⟩ := ih hh ho
    obtain ⟨M,hen,hstep⟩ := choose_move (show N.Step a π.head from h)
    refine ⟨M :: l,⟨hen,by rw [RelSeries.head_cons,hstep]; exact hl⟩,
      by rw [List.length_cons,he,RelSeries.cons_length],?_⟩
    intro p w hw
    rw [RelSeries.head_cons,scan,List.mem_append,hstep] at hw
    rcases hw with hw|hw
    · rw [jump,hstep] at hw
      split at hw
      · contradiction
      exact ⟨_,in_cons π h π.head_mem,List.mem_singleton.mp hw⟩
    obtain ⟨a',ha',hw⟩ := hm p w hw
    exact ⟨_,in_cons π h ha',hw⟩

theorem fits (π : N.RunPath x) (hh : π.head = N.initCfg x)
    (ho : π.last.output = [true]) (hs : π.space ≤ S) (ht : π.length ≤ T)
    (ha : a ∈ π) : SnapshotFits (min S (k*(T+1))) a.workOutputSnap := by
  obtain ⟨i,rfl⟩ := RelSeries.mem_def.mp ha
  have hs' : space (π.take i) ≤ π.space :=
    sum_le_sum (fun j _ => card_le_card (π.visitedByTapeHead_take_subset i j))
  have hu : π.space ≤ k*(T+1) :=
    π.space_le_mul_time_add_one.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ht))
  have hv : (π i).output.length ≤ π.last.output.length :=
    π.length_output_mono (Fin.le_last i)
  rw [ho] at hv
  have hh' : (π.take i).head = N.initCfg x := by rw [RelSeries.head_take,hh]
  simpa only [RelSeries.last_take] using
    Coins.path_fits (π.take i) hh' (hs'.trans (le_min hs hu)) (by
      rw [RelSeries.last_take]; exact hv)

def Fast (N : MultiTapeNTM k Bool Q) (x : List Bool) (T S : ℕ) :=
  ∃ π : N.ComputationPath x, π.last.Halted ∧ π.last.output = [true] ∧
    π.time ≤ T ∧ π.space ≤ S

theorem fast (ht : N.RunsInTime x T) (hs : N.RunsInSpace x S) (ha : N.Accepts x) :
    Fast N x T S := by
  obtain ⟨π,hπ,ho⟩ := (MultiTapeNTM.accepts_iff_exists_time_eq ht).mp ha
  exact ⟨π,ht π hπ.ge,ho,hπ.le,hs π⟩

theorem Fast.accepts (H : Fast N x T S) : N.Accepts x := by
  obtain ⟨π,hh,ho,_⟩ := H
  exact ⟨π,hh,ho⟩

structure Record (N : MultiTapeNTM k Bool Q) (x : List Bool) (T S : ℕ) where
  run : List (MultiTapeTM k Bool Q)
  accepted : Branch N (N.initCfg x) run
  time : run.length ≤ T
  bounded : ∀ p w, w ∈ scan p (N.initCfg x) run → SnapshotFits (min S (k*(T+1))) w

def Fast.record (H : Fast N x T S) : Record N x T S := Classical.choice (by
  obtain ⟨π,hh,ho,ht,hs⟩ := H
  obtain ⟨l,hl,he,hm⟩ := realize π.toRunPath hh ho
  rw [π.head_eq] at hl hm
  refine ⟨⟨l,hl,he.trans_le ht,?_⟩⟩
  intro p w hw
  obtain ⟨a,ha,rfl⟩ := hm p w hw
  exact fits π.toRunPath π.head_eq ho hs ht ha)


end Paths

end QGCT.Catalog.Split
