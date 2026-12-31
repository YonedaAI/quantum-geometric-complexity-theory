module

public import QGCT.Gap.MaskCut
public import QGCT.BooleanSemantics.MaskedFunctions

/-!
# Each binary reader misses a row

The new input toggles the result on every row of the old cube.
A binary reader of this input is fixed on at least one side, so
unless it reproduces the input up to sign it misses some toggle.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {p : Program signature (n+1) k}
  {t u w : Tap (n+1)} {v : Wire (n+1)} {c : Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def pin (c : Bool) (x : BitString n) : BitString (n+1) := Fin.cons c x

def Moves (v : Wire (n+1)) (x : BitString n) := v (pin false x) ≠ v (pin true x)

theorem pin_minor (c : Bool) : Minor (pin (n:=n) c) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl (by intro a; simp [source,pin])
  | succ i => exact Or.inr ⟨i,by funext a; simp [source,pin]⟩

theorem source_flat (c : Bool) : Flat (pin (n:=n) c) (source 0) := by
  intro a
  simp [source,pin]

theorem output_live (hf : ¬ Static f) (c : Bool) : ¬ Flat (pin c) (balancedLift f) := by
  intro h
  apply hf
  refine ⟨f (ground n),funext (fun x => ?_)⟩
  simpa [pin] using h x

theorem output_toggles (f : Wire n) (x : BitString n) : Moves (normalize (balancedLift f)) x := by
  simp [Moves,pin,normalize]

theorem blocked (hf : Flat (pin c) v) (hl : v (ground (n+1)) = false)
    (hne : v ≠ source 0) : ∃ x, ¬ Moves v x := by
  by_contra! hh
  have hg : pin false (ground n) = ground (n+1) := by
    funext i
    cases i using Fin.cases <;> simp [pin,ground]
  have h0 : v (pin false (ground n)) = false := hg ▸ hl
  have h1 : v (pin true (ground n)) = true := by
    have h := hh (ground n)
    unfold Moves at h
    rw [h0] at h
    exact Bool.eq_true_of_not_eq_false h.symm
  apply hne
  funext s
  obtain ⟨b,x,rfl⟩ : ∃ b x, pin b x = s := ⟨s 0,Fin.tail s,Fin.cons_self_tail s⟩
  have h := hh x
  unfold Moves at h
  have ha := hf x
  have hs : source 0 (pin b x) = b := by simp [pin,source]
  rw [hs]
  cases c <;> cases b <;> rw [h0] at * <;> first | assumption | simp_all

def Target (p : Program signature (n+1) k) :=
  ∀ (x : BitString n) (E : Finset (Wire (n+1))), source 0 ∈ E →
    (∀ u ∈ E, ∃ c, Flat (pin c) u) → ∃ t ∈ taps p, Cross E (pin false x) (pin true x) t

theorem target (hf : ¬ Static f) (hp : balancedLift f ∈ available interpretation p) :
    Target p := by
  intro x E he hb
  apply cut hp _ _ (output_toggles f x)
  · intro i hi
    cases i using Fin.cases with
    | zero => exact he
    | succ i => exact (hi (by simp [pin])).elim
  intro h
  obtain ⟨a,ha⟩ := hb _ h
  exact output_live hf a (flat_normalize.mp ha)

structure Reader (p : Program signature (n+1) k) (t : Tap (n+1)) : Prop where
  mem : t ∈ taps p
  reads : t.reads (source 0)
  fresh : t.out ≠ source 0
  nonzero : t.out ≠ fun _ => false

theorem Reader.loss (ht : Reader p t) (c : Bool) : t ∈ losses (pin c) p := by
  refine mem_filter.mpr ⟨ht.mem,ht.nonzero,?_⟩
  rcases ht.reads with h|h
  · exact Or.inl (h ▸ source_flat c)
  exact Or.inr (h ▸ source_flat c)

theorem Reader.side (ht : Reader p t) : ∃ c, Flat (pin c) t.out := by
  obtain ⟨c,hc⟩ := (valid ht.mem).stops ht.reads
  exact ⟨c,fun _ => hc _ _ (by simp [pin,source]) (by simp [pin,source])⟩

theorem Reader.misses (ht : Reader p t) : ∃ x, ¬ Moves t.out x := by
  obtain ⟨c,hc⟩ := ht.side
  exact blocked hc (valid ht.mem).1 ht.fresh

theorem Target.first (hp : Target p) (x : BitString n) :
    ∃ t, Reader p t ∧ Moves t.out x := by
  obtain ⟨t,ht,hc⟩ := hp x {source 0} (mem_singleton_self _) (by
    intro u hu
    rw [mem_singleton.mp hu]
    exact ⟨false,source_flat _⟩)
  obtain ⟨w,hw,hread,_⟩ := hc.via
  rw [mem_singleton.mp hw] at hread
  exact ⟨t,⟨ht,hread,fun he => hc.fresh (mem_singleton.mpr he),hc.nonzero⟩,hc.moves⟩

theorem Target.pair (hp : Target p) :
    ∃ t u, Reader p t ∧ Reader p u ∧ t.out ≠ u.out := by
  obtain ⟨t,ht,_⟩ := hp.first (ground n)
  obtain ⟨x,hx⟩ := ht.misses
  obtain ⟨u,hu,he⟩ := hp.first x
  exact ⟨t,u,ht,hu,fun e => hx (e.symm ▸ he)⟩

end QGCT.Gap.PairTests.Isolation.Xor
