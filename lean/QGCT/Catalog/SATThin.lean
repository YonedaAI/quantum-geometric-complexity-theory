module

public import QGCT.Catalog.SATJoin
public import QGCT.Catalog.SATPack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace

/-!
# Two facts about actual rejecting computations

Until a crossing of the earlier input cut, the head cannot cross
the later cut. At every time the partial output is empty or the
one-bit negative answer. The second fact reduces the alphabet size
to two thirds of the canonical snapshot count.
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

namespace Paired

variable {w : List Bool} {u v : ℕ}

theorem ordered (hu : 1 ≤ u) (hv : u ≤ v) (he : crossingCount M w T u = 0) :
    crossingCount M w T v = 0 := by
  rw [crossingCount,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem] at he ⊢
  have hp (t : ℕ) (ht : t ≤ T) : (M.runFrom (M.initCfg w) t).inputPos.val ≤ u := by
    induction t with
    | zero =>
      change (1 : Fin (w.length+2)).val ≤ u
      simpa using hu
    | succ t ih =>
      have ht' : isCrossingTrans M w u t = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact he t (List.mem_filter.mpr ⟨List.mem_range.mpr ht,h⟩)
      simp only [isCrossingTrans,bne_eq_false_iff_eq,decide_eq_decide] at ht'
      exact ht'.mp (ih (by omega))
  intro t h
  obtain ⟨ht,hc⟩ := List.mem_filter.mp h
  have hlt := List.mem_range.mp ht
  simp only [isCrossingTrans,decide_eq_true ((hp t hlt.le).trans hv),
    decide_eq_true ((hp _ hlt).trans hv)] at hc
  contradiction

abbrev TapePart (k s : ℕ) :=
  (Fin k → Fin (s+1)) × (ab : ValidTapeBounds k s) ×
    ((i : Fin k) → Fin ((ab.val i).1.val + (ab.val i).2.val + 1) → Option Bool)

abbrev Small (k : ℕ) (Q : Type) (s : ℕ) := Option Q × Bool × TapePart k s

theorem small_card [Fintype Q] (k s : ℕ) :
    3 * Fintype.card (Small k Q s) ≤ 2 * Fintype.card (CanonicalSnapshot k Q s) := by
  change _ ≤ 2 * Fintype.card (Option Q × Fin 3 × TapePart k s)
  simp only [Small,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

def shrink (x : CanonicalSnapshot k Q S) : Small k Q S :=
  (x.1,decide (x.2.1 = 1),x.2.2)

def expand (x : Small k Q S) : CanonicalSnapshot k Q S :=
  (x.1,if x.2.1 then 1 else 0,x.2.2)

theorem small_id (x : {s : WorkOutputSnap k Bool Q // SnapshotFits S s})
    (hx : x.val.output <+: [false]) :
    expand (shrink (encodeSnap S x)) = encodeSnap S x := by
  have hu : x.val.output = [] ∨ x.val.output = [false] := by
    by_cases h : x.val.output.length = 0
    · exact Or.inl (List.length_eq_zero_iff.mp h)
    exact Or.inr (hx.eq_of_length_le (by simp; omega))
  have hh : (encodeSnap S x).2.1 = 0 ∨ (encodeSnap S x).2.1 = 1 := by
    change encodeSmallOutput x.val.output = 0 ∨ encodeSmallOutput x.val.output = 1
    rcases hu with h|h <;> rw [h] <;> decide
  generalize encodeSnap S x = z at hh ⊢
  rcases z with ⟨a,b,c⟩
  change b = 0 ∨ b = 1 at hh
  rcases hh with rfl|rfl <;> rfl

def full (H : M.ComputesInTimeAndSpace w [false] T S) (u : ℕ) :
    List {s : WorkOutputSnap k Bool Q // SnapshotFits (min S (k*(T+1))) s} :=
  (crossingTimes M w T u).map fun t => ⟨_,snapshotFits_runFrom M H (t+1)⟩

def thin (H : M.ComputesInTimeAndSpace w [false] T S) (u : ℕ) :
    List (Small k Q (min S (k*(T+1)))) :=
  ((full H u).map (encodeSnap _)).map shrink

theorem thin_length (H : M.ComputesInTimeAndSpace w [false] T S) (u : ℕ) :
    (thin H u).length = crossingCount M w T u := by
  simp [thin,full,crossingCount]

theorem expand_thin (H : M.ComputesInTimeAndSpace w [false] T S) (u : ℕ) :
    (thin H u).map expand = (full H u).map (encodeSnap _) := by
  simp only [thin,List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact small_id _ (H.output_runFrom_prefix (t+1))

theorem restore {z : List Bool} {H : M.ComputesInTimeAndSpace w [false] T S}
    {H' : M.ComputesInTimeAndSpace z [false] T S} (he : thin H u = thin H' u) :
    crossingSeq M w T u = crossingSeq M z T u := by
  have hm := congrArg (List.map expand) he
  rw [expand_thin,expand_thin] at hm
  have hx := List.map_injective_iff.mpr (encodeSnap_injective _) hm
  simpa only [full,List.map_map,Function.comp_def,crossingSeq] using
    congrArg (List.map Subtype.val) hx

end Paired

end QGCT.Catalog.Split
