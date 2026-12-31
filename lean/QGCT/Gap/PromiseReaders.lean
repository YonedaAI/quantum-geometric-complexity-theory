module

public import QGCT.Gap.PromiseTransfer

/-!
# Binary readers under a promise

The old rows may be restricted to the image of any map.
Collect all wires acting like the mask bit, in either
polarity, on those rows. When a binary gate leaves this
set its output necessarily misses a promised toggle.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics

variable {ρ : BitString n → BitString n} {c b : Bool}
  {p : Program signature (n+1) k} {t u w : Tap (n+1)} {v : Wire (n+1)}

def pinAt (ρ : BitString n → BitString n) (c : Bool) := Xor.pin c ∘ ρ

def Alias (ρ : BitString n → BitString n) (v : Wire (n+1)) :=
  ∃ a, ∀ c s, v (pinAt ρ c s) = (c ^^ a)

def aliases (ρ : BitString n → BitString n) := univ.filter (Alias ρ)

@[simp] theorem mem_aliases : v ∈ aliases ρ ↔ Alias ρ v := by simp [aliases]

theorem alias_primary (ρ : BitString n → BitString n) : Alias ρ (source 0) :=
  ⟨false,by intro c s; simp [pinAt,Xor.pin,source]⟩

theorem Alias.flat (h : Alias ρ v) (c : Bool) : Flat (pinAt ρ c) v := by
  obtain ⟨a,ha⟩ := h
  intro s
  rw [ha,ha]

theorem Alias.of_moves (he : Flat (pinAt ρ c) v)
    (hm : ∀ x, Moves v (ρ x)) : Alias ρ v := by
  refine ⟨c ^^ v (pinAt ρ c (ground n)),?_⟩
  intro b s
  rw [← he s]
  have hh : v (pinAt ρ false s) ≠ v (pinAt ρ true s) := hm s
  exact (by decide : ∀ (b c : Bool) (f : Bool → Bool), f false ≠ f true →
    f b = (b ^^ (c ^^ f c))) b c (fun d => v (pinAt ρ d s)) hh

structure Toggles (ρ : BitString n → BitString n) (v : Wire (n+1)) : Prop where
  moves : ∀ x, Moves v (ρ x)
  live : ∀ c, ¬Flat (pinAt ρ c) v

theorem Toggles.cut (hv : Toggles ρ v) (hp : v ∈ available interpretation p)
    (x : BitString n) (E : Finset (Wire (n+1))) (he : aliases ρ ⊆ E)
    (hh : ∀ w ∈ E, ∃ c, Flat (pinAt ρ c) w) :
    ∃ t ∈ taps p, Cross E (pinAt ρ false x) (pinAt ρ true x) t := by
  have hd : normalize v (pinAt ρ false x) ≠ normalize v (pinAt ρ true x) := by
    simpa [Moves,normalize,pinAt] using hv.moves x
  apply Xor.cut hp _ _ hd
  · intro i hi
    cases i using Fin.cases with
    | zero => exact he (mem_aliases.mpr (alias_primary _))
    | succ i => exact (hi (by simp [pinAt,Xor.pin])).elim
  intro h
  obtain ⟨c,hc⟩ := hh _ h
  exact hv.live c (flat_normalize.mp hc)

structure Port (ρ : BitString n → BitString n) (p : Program signature (n+1) k)
    (t : Tap (n+1)) : Prop where
  mem : t ∈ taps p
  reads : ∃ u, Alias ρ u ∧ t.reads u
  fresh : ¬Alias ρ t.out
  nonzero : t.out ≠ fun _ => false

theorem Port.loss (ht : Port ρ p t) (c : Bool) : t ∈ Xor.losses (pinAt ρ c) p := by
  obtain ⟨w,hw,hr⟩ := ht.reads
  refine mem_filter.mpr ⟨ht.mem,ht.nonzero,?_⟩
  rcases hr with rfl|rfl
  · exact Or.inl (hw.flat c)
  exact Or.inr (hw.flat c)

theorem Port.side (ht : Port ρ p t) : ∃ c, Flat (pinAt ρ c) t.out := by
  obtain ⟨w,⟨a,ha⟩,hr⟩ := ht.reads
  obtain ⟨c,hc⟩ := (Xor.valid ht.mem).stops hr
  exact ⟨c ^^ a,fun _ => hc _ _ (by simp [ha]) (by simp [ha])⟩

theorem Port.misses (ht : Port ρ p t) : ∃ x, ¬ Moves t.out (ρ x) := by
  obtain ⟨c,hc⟩ := ht.side
  by_contra! hm
  exact ht.fresh (Alias.of_moves hc hm)

theorem Toggles.first (hv : Toggles ρ v) (hp : v ∈ available interpretation p)
    (x : BitString n) : ∃ t, Port ρ p t ∧ Moves t.out (ρ x) := by
  obtain ⟨t,ht,ha⟩ := hv.cut hp x (aliases ρ) Finset.Subset.rfl
    (fun w hw => ⟨false,(mem_aliases.mp hw).flat _⟩)
  obtain ⟨u,hu,hr,_⟩ := ha.via
  exact ⟨t,⟨ht,⟨_,mem_aliases.mp hu,hr⟩,mt mem_aliases.mpr ha.fresh,ha.nonzero⟩,ha.moves⟩

theorem Toggles.pair (hv : Toggles ρ v) (hp : v ∈ available interpretation p) :
    ∃ t u, Port ρ p t ∧ Port ρ p u ∧ t.out ≠ u.out := by
  obtain ⟨t,ht,_⟩ := hv.first hp (ground n)
  obtain ⟨x,hx⟩ := ht.misses
  obtain ⟨u,hu,he⟩ := hv.first hp x
  exact ⟨t,u,ht,hu,fun e => hx (e.symm ▸ he)⟩

end QGCT.Gap.PairTests.Isolation.Promise
