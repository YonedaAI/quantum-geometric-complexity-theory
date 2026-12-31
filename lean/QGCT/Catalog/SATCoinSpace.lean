module

public import QGCT.Catalog.SATCoinReplay

/-!
# Fitting branch snapshots to the visited-cell budget

Taking each possible earlier endpoint of a nondeterministic run path
shows its visited positions on a tape form an interval. This also
bounds every nonblank cell at the end of the path. No factor for the
number of tapes or the step index is added to the snapshot width.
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

open MultiTapeNTM.RunPath

variable {N : MultiTapeNTM k Bool Q}

theorem visited (π : N.RunPath x) (i : Fin k) :
    ∃ L R, π.visitedByTapeHead i = Finset.Icc L R := by
  let V := π.visitedByTapeHead i
  have hV : V.Nonempty := ⟨_,π.mem_visitedByTapeHead.mpr ⟨_,π.head_mem,rfl⟩⟩
  have hsub (w : ℤ) (hw : w ∈ V) : uIcc (π.head.workTapePos i) w ⊆ V := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp hw
    have hh := (uIcc_workTapePos_subset_visitedByTapeHead (π.take n) i).trans
      (π.visitedByTapeHead_take_subset n i)
    rw [RelSeries.head_take,RelSeries.last_take] at hh
    exact hh
  refine ⟨V.min' hV,V.max' hV,Subset.antisymm ?_ ?_⟩
  · exact fun z hz => mem_Icc.mpr ⟨min'_le V z hz,le_max' V z hz⟩
  intro z hz
  obtain ⟨hl,hr⟩ := mem_Icc.mp hz
  rcases le_total z (π.head.workTapePos i) with h|h
  · exact hsub _ (min'_mem V hV) (mem_uIcc.mpr
      ⟨inf_le_right.trans hl,h.trans le_sup_left⟩)
  · exact hsub _ (max'_mem V hV) (mem_uIcc.mpr
      ⟨inf_le_left.trans h,hr.trans le_sup_right⟩)

theorem path_fits (π : N.RunPath x) (hh : π.head = N.initCfg x)
    (hs : π.space ≤ S) (ho : π.last.output.length ≤ 1) :
    SnapshotFits S π.last.workOutputSnap := by
  constructor
  · dsimp only [Cfg.workOutputSnap]
    rcases he : π.last.output with _ | ⟨t,_ | l⟩
    · exact Or.inl rfl
    · cases t <;> simp
    · rw [he] at ho
      simp at ho
  choose L R hLR using visited π
  have bounds (i : Fin k) : L i ≤ 0 ∧ 0 ≤ R i := by
    apply mem_Icc.mp
    rw [← hLR]
    exact π.mem_visitedByTapeHead.mpr ⟨_,π.head_mem,by rw [hh]; rfl⟩
  refine ⟨fun i => (-L i).toNat,fun i => (R i).toNat,?_,fun i => ?_,fun i z hz => ?_⟩
  · refine (sum_congr rfl fun i _ => ?_).trans_le hs
    rw [spaceUsedByTape,hLR,Int.card_Icc]
    have := bounds i
    dsimp only
    omega
  · have hx : π.last.workTapePos i ∈ π.visitedByTapeHead i :=
      π.mem_visitedByTapeHead.mpr ⟨_,π.last_mem,rfl⟩
    rw [hLR,mem_Icc] at hx
    dsimp only [Cfg.workOutputSnap]
    omega
  · by_contra h
    have hx := π.mem_visitedByTapeHead_of_workTapes_ne (i := i) (z := z)
      (by rw [hh]; exact h)
    rw [hLR,mem_Icc] at hx
    dsimp only at hz
    omega

theorem prefix_fits (hs : P.toNTM.RunsInSpace x S) (ht : ca.length ≤ T)
    (ho : (P.stepCoins ca (P.toNTM.initCfg x)).output.length ≤ 1) :
    SnapshotFits (min S (k*(T+1))) (P.stepCoins ca (P.toNTM.initCfg x)).workOutputSnap := by
  obtain ⟨π,hh,hl,hf⟩ := (P.exists_runPath_toNTM_iff (c := P.toNTM.initCfg x)
    (n := ca.length) (c' := P.stepCoins ca (P.toNTM.initCfg x))).mpr ⟨ca,rfl,rfl⟩
  rw [← hf] at ho ⊢
  exact path_fits π hh (le_min (hs ⟨π,hh⟩)
    (π.space_le_mul_time_add_one.trans (Nat.mul_le_mul_left k
      (Nat.succ_le_succ (hl.trans_le ht))))) ho


end Coins

end QGCT.Catalog.Split
