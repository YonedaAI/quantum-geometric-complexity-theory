module

public import QGCT.Gap.DirectSimulate

/-!
# Monitoring inactive wires on a negative promise

The detector set certifies that all simulated wires
still match the original restriction. A gate with an
inactive parent cannot be the first discrepancy at
an inactive output. Such a gate is free.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {S T : Pool r} {u v w : Wire r} {W : Finset (Wire r)} {G : Finset (Wire n)}

structure Slice (n r : ℕ) where
  map : BitString r → BitString n
  dark : BitString r → Prop
  zero : dark (ground r)
  free : Fin r → Fin n
  inputs : ∀ i, (∃ c : Bool, ∀ s, map s i = c) ∨
    ∃ j, free j = i ∧ ∀ s, map s i = s j

/-- Free coordinates forced to zero by the negative promise
can act as initial warning signals without simulation. -/
def Slice.hidden (ρ : Slice n r) :=
  univ.filter (fun i : Fin r => ∀ s, ρ.dark s → s i = false)

def Slice.Cold (ρ : Slice n r) (x : Wire n) :=
  ∀ s, ρ.dark s → x (ρ.map s) = x (ρ.map (ground r))

def Slice.Live (ρ : Slice n r) (x : Wire n) := ¬ ρ.Cold x

def DetectorsQuiet (W : Finset (Wire r)) (s : BitString r) := ∀ w ∈ W, w s = w (ground r)

structure Tracks (ρ : Slice n r) (G : Finset (Wire n))
    (S : Pool r) (W : Finset (Wire r)) : Prop where
  constants : ∀ c : Bool, (fun _ => c) ∈ S
  available : ∀ w ∈ W, w ∈ S
  safe : ∀ s, ρ.dark s → DetectorsQuiet W s
  calm : ∀ x ∈ base n ∪ G, ρ.Cold x → ∀ s, DetectorsQuiet W s → x (ρ.map s) = x (ρ.map (ground r))
  model : ∀ x ∈ base n ∪ G, ∃ w ∈ S, ∀ s, DetectorsQuiet W s → w s = x (ρ.map s)

def Accounts (ρ : Slice n r) (G : Finset (Wire n)) (b : ℕ) :=
  ∃ S W k, Tracks ρ G S W ∧ Signed S k ∧ k + W.card ≤ b

variable {ρ : Slice n r} {A B : BitString r}

theorem quiet_zero (W : Finset (Wire r)) : DetectorsQuiet W (ground r) := fun _ _ => rfl

theorem Slice.Live.covers (h : ρ.Live x) (a : BitString r) :
    ∃ b, ρ.dark b ∧ x (ρ.map a) = x (ρ.map b) := by
  by_cases he : x (ρ.map a) = x (ρ.map (ground r))
  · exact ⟨_,ρ.zero,he⟩
  unfold Live Cold at h
  push Not at h
  obtain ⟨b,hb,hn⟩ := h
  exact ⟨b,hb,other_value (Ne.symm he) (Ne.symm hn)⟩

theorem Slice.Cold.variation (h : ρ.Cold z) (hd : Depends z x y)
    (hx : ρ.Cold x) (ha : x (ρ.map A) = x (ρ.map (ground r)))
    (hy : ρ.Cold y → y (ρ.map A) = y (ρ.map (ground r))) :
    z (ρ.map A) = z (ρ.map (ground r)) := by
  have hh : ∃ b, ρ.dark b ∧ y (ρ.map A) = y (ρ.map b) := by
    by_cases he : ρ.Cold y
    · exact ⟨_,ρ.zero,hy he⟩
    exact Live.covers he A
  obtain ⟨b,hb,he⟩ := hh
  rw [← h _ hb]
  exact by_contra fun hn => (hd _ _ hn).elim (fun hg => hg (ha.trans (hx b hb).symm))
    (fun hg => hg he)

theorem Tracks.pick (h : Tracks ρ G S W) (hx : x ∈ base n ∪ G) :
    ∃ u ∈ S, (∀ s, DetectorsQuiet W s → u s = x (ρ.map s)) ∧
      (¬ ρ.Live x → ∀ s t, u s = u t) := by
  by_cases he : ρ.Cold x
  · exact ⟨_,h.constants (x (ρ.map (ground r))),fun s hs => (h.calm _ hx he s hs).symm,
      fun _ _ _ => rfl⟩
  obtain ⟨u,hu,ha⟩ := h.model _ hx
  exact ⟨u,hu,ha,fun hh => (hh he).elim⟩

theorem Tracks.save (h : Tracks ρ G S W) (hx : x ∈ base n ∪ G) (hy : y ∈ base n ∪ G)
    (hd : Depends z x y) (hn : ¬ (ρ.Live x ∧ ρ.Live y)) (hz : ρ.Cold z)
    (s : BitString r) (hs : DetectorsQuiet W s) : z (ρ.map s) = z (ρ.map (ground r)) := by
  rcases not_and_or.mp hn with ha|ha
  · have hc : ρ.Cold x := by_contra ha
    exact hz.variation hd hc (h.calm _ hx hc _ hs) (fun hh => h.calm _ hy hh _ hs)
  have hc : ρ.Cold y := by_contra ha
  exact hz.variation (fun a b he => (hd a b he).symm) hc
    (h.calm _ hy hc _ hs) (fun hh => h.calm _ hx hh _ hs)

theorem Tracks.extend (h : Tracks ρ G S W)
    (hv : ∀ s, DetectorsQuiet W s → v s = z (ρ.map s))
    (hh : ρ.Cold z → ∀ s, DetectorsQuiet W s → z (ρ.map s) = z (ρ.map (ground r))) :
    Tracks ρ (insert z G) (insert v S) W := by
  refine ⟨fun c => Set.mem_insert_of_mem _ (h.constants c),
    fun _ hw => Set.mem_insert_of_mem _ (h.available _ hw),h.safe,?_,?_⟩
  · intro x hx
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact hh
    exact h.calm x hx
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact ⟨v,Set.mem_insert _ _,hv⟩
  obtain ⟨w,hw,he⟩ := h.model _ hx
  exact ⟨w,Set.mem_insert_of_mem _ hw,he⟩

theorem Tracks.detect (h : Tracks ρ G S W)
    (hv : ∀ s, DetectorsQuiet W s → v s = z (ρ.map s)) (hz : ρ.Cold z) :
    Tracks ρ (insert z G) (insert v S) (insert v W) := by
  have hq (s : BitString r) (hs : DetectorsQuiet (insert v W) s) : DetectorsQuiet W s :=
    fun _ hw => hs _ (mem_insert_of_mem hw)
  refine ⟨fun c => Set.mem_insert_of_mem _ (h.constants c),?_,?_,?_,?_⟩
  · intro w hw
    exact Set.mem_insert_iff.mpr ((mem_insert.mp hw).imp_right (h.available w))
  · intro s hs w hw
    rcases mem_insert.mp hw with rfl|hw
    · rw [hv s (h.safe s hs),hv _ (quiet_zero W),hz _ hs]
    exact h.safe _ hs w hw
  · intro x hx hc s hs
    rw [union_insert,mem_insert] at hx
    rcases hx with rfl|hx
    · exact (hv s (hq _ hs)).symm.trans
        ((hs v (mem_insert_self _ _)).trans (hv _ (quiet_zero W)))
    exact h.calm x hx hc s (hq _ hs)
  intro x hx
  rw [union_insert,mem_insert] at hx
  rcases hx with rfl|hx
  · exact ⟨v,Set.mem_insert _ _,fun s hs => hv s (hq _ hs)⟩
  obtain ⟨w,hw,he⟩ := h.model _ hx
  exact ⟨w,Set.mem_insert_of_mem _ hw,fun s hs => he s (hq _ hs)⟩

end QGCT.Gap.PairTests
