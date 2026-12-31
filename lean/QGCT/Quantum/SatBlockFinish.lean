module

public import QGCT.Quantum.SatBlockLogic

/-!
# Port counts in the completed CSLib circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {U : Finset (Wire L m)} {W : List (Wire L m)}

def close (P : Program signature L m) (w : Wire L m) : Circuit signature L 1 :=
  ⟨P,fun _ => w⟩

lemma single_use (P : Program signature L m) (u w : Wire L m)
    (hs : readers P u + [w].count u ≤ 1) :
    readers P u + (if u = w then 1 else 0) ≤ 1 := by
  by_cases h : u = w
  · subst u; simpa [List.count_cons] using hs
  simpa [List.count_cons,h,Ne.symm h] using hs

lemma Frame.cover (h : Frame e η P U [w] S R g p) :
    signals (close P w) ⊆ U := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  by_contra hn
  have ht := h.privateUse (.gate i) hn
  have hx := (mem_shared _).mp hi
  have hd := readers_eq (close P w) (.gate i)
  rw [uses,← hd] at hx
  change 2 ≤ readers P (.gate i) + (if .gate i = w then 1 else 0) at hx
  exact (Nat.not_succ_le_self 1) (hx.trans (single_use _ _ _ ht))

def amount (C : Circuit signature L 1) (e : BitString n → BitString L) (η : ℕ → ℕ) :=
  ∑ w ∈ signals C, η (SatConditional.least C e w univ)

lemma Frame.amount_le (h : Frame e η P U [w] S R g p) :
    amount (close P w) e η ≤ p := by
  have hh : amount (close P w) e η =
      ∑ v ∈ signals (close P w), price e η P v := by
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [← minimum_eq]
    rfl
  rw [hh]
  exact (sum_le_sum_of_subset_of_nonneg h.cover (fun _ _ _ => Nat.zero_le _)).trans h.bound

theorem Ready.finish (h : Ready e η S [f] g p) :
    ∃ C : Circuit signature L 1, response C e = f ∧ C.size ≤ g ∧ amount C e η ≤ p := by
  obtain ⟨m,P,U,W,h⟩ := h
  have hx := h.stack
  match W with
  | [] => simp at hx
  | w :: v :: R => simp at hx
  | [w] =>
    rw [List.map_singleton,List.singleton_inj] at hx
    exact ⟨close P w,hx,h.size,h.amount_le⟩


end QGCT.Quantum.SatBlock
