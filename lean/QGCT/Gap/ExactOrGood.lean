module

public import QGCT.Gap.ExactOrBook

/-!
# Which signals can be suppressed by positive alarms?

All constant restrictions and all signals with a low raw
representative on the negative rows qualify. So does a gate
whose parents qualify or which is controlled by one qualifying
parent. The rule refers to the designated program graph.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

def ref (ρ : Slice n r) := ρ.map (ground r)

def Controls (ρ : Slice n r) (x z : Wire n) :=
  ∀ t, x t = x (ref ρ) → z t = z (ref ρ)

def HasLow (ρ : Slice n r) (A : Book n) (x : Wire n) :=
  ∃ u ∈ A, A.tag u = x ∧ A.Allows (u (ref ρ))

inductive Good (P : Scheme D) (A : Book n) (ρ : Slice n r) : Wire n → Prop
  | flat {x : Wire n} (h : Flat ρ.map x) : Good P A ρ x
  | low {x : Wire n} (h : ρ.Cold x) (ha : HasLow ρ A x) : Good P A ρ x
  | both {z : Wire n} (hz : z ∈ P.gates) (h : ∀ x ∈ P.args z, Good P A ρ x) : Good P A ρ z
  | fixed {z x : Wire n} (hz : z ∈ P.gates) (hx : x ∈ P.args z) (h : Good P A ρ x)
      (hc : Controls ρ x z) : Good P A ρ z

theorem Good.cold (h : Good P A ρ x) : ρ.Cold x := by
  induction h with
  | flat h => exact fun s _ => h s
  | low h => exact h
  | both hz _ ih => exact fun s hs => same hz (fun _ hx => ih _ hx s hs)
  | fixed _ _ _ hc ih => exact fun s hs => hc _ (ih s hs)

theorem Good.source (h : Good P A ρ x) (hx : x ∈ base n) :
    Flat ρ.map x ∨ HasLow ρ A x := by
  cases h with
  | flat h => exact Or.inl h
  | low _ h => exact Or.inr h
  | both hz | fixed hz => exact (P.fresh _ hz hx).elim

def Same (ρ σ : Slice n r) (x : Wire n) := ∀ s, x (ρ.map s) = x (σ.map s)

theorem Same.value (h : Same ρ σ x) (he : A.tag u = x) : Same ρ σ u := by
  subst x
  exact fun s => by simpa [Book.tag] using h s

theorem Good.move (h : Good P A ρ z) (hd : ∀ s, ρ.dark s ↔ σ.dark s) (he : Same ρ σ z)
    (ha : z ∈ P.gates → ∀ x ∈ P.args z, Same ρ σ x ∧ (Good P A ρ x → Good P A σ x)) :
    Good P A σ z := by
  cases h with
  | flat h => exact .flat (fun s => (he s).symm.trans ((h s).trans (he _)))
  | low h hl =>
    obtain ⟨u,hu,ho,hv⟩ := hl
    exact .low (fun s hs => (he s).symm.trans ((h s ((hd s).mpr hs)).trans (he _)))
      ⟨u,hu,ho,by unfold ref; rw [← he.value ho]; exact hv⟩
  | both hz h => exact .both hz (fun x hx => (ha hz _ hx).2 (h _ hx))
  | fixed hz hx hu hc =>
    exact .fixed hz hx ((ha hz _ hx).2 hu) (fun s hs =>
      (hc s (hs.trans ((ha hz _ hx).1 _).symm)).trans (he _))

def Affected (P : Scheme D) (A : Book n) (ρ σ : Slice n r) (x : Wire n) :=
  ¬ (Same ρ σ x ∧ (Good P A ρ x → Good P A σ x))

theorem affected_origin {i : Fin n} (hd : ∀ s, ρ.dark s ↔ σ.dark s)
    (ha : ∀ s, Along i (ρ.map s) (σ.map s)) : P.Origin (source i) (Affected P A ρ σ) := by
  constructor
  · intro x hx hn
    obtain ⟨j,rfl⟩ := mem_base.mp hx
    by_contra he
    have hu : Same ρ σ (source j) := fun s => by_contra fun h => he (congrArg source (ha s j h))
    exact hn ⟨hu,fun h => h.move hd hu (fun hg => (P.fresh _ hg
      (mem_base.mpr ⟨_,rfl⟩)).elim)⟩
  intro z hz hn
  by_contra! h
  have hh (x) (hx : x ∈ P.args z) : Same ρ σ x ∧ (Good P A ρ x → Good P A σ x) :=
    by_contra (h x hx)
  have he : Same ρ σ z := fun s => same hz (fun x hx => (hh x hx).1 s)
  exact hn ⟨he,fun h => h.move hd he (fun _ => hh)⟩

theorem sibling_good {i : Fin n} (h : Trail P i x) (hu : P.Unique x z)
    (hy : y ∈ P.args z) (hn : y ≠ x) (hd : ∀ s, ρ.dark s ↔ σ.dark s)
    (ha : ∀ s, Along i (ρ.map s) (σ.map s)) (hg : Good P A ρ y) :
    Good P A σ y := by
  obtain ⟨c,_⟩ := h.path
  have hh : Same ρ σ y ∧ (Good P A ρ y → Good P A σ y) :=
    by_contra (c.sibling hu hy hn (affected_origin hd ha))
  exact hh.2 hg

def blocked (P : Scheme D) (A : Book n) (ρ : Slice n r) (z : Wire n) :=
  Flat ρ.map z ∨ ∃ x ∈ P.args z, Good P A ρ x ∧ Controls ρ x z

def waste (P : Scheme D) (A : Book n) (ρ : Slice n r) (z : Wire n) :=
  if blocked P A ρ z ∧ (∃ y ∈ P.args z, ¬Good P A ρ y) then 1 else 0

def noWaste (P : Scheme D) (A : Book n) (ρ : Slice n r) :=
  ∀ z ∈ P.gates, blocked P A ρ z → ∀ y ∈ P.args z, Good P A ρ y

def goodSet (P : Scheme D) (A : Book n) (ρ : Slice n r) :=
  P.all.filter (Good P A ρ)

def positive (P : Scheme D) (A : Book n) (ρ : Slice n r) :=
  (∑ x ∈ goodSet P A ρ, P.excess x) + ∑ z ∈ P.gates, waste P A ρ z

theorem clean (h : positive P A ρ ≤ 3) (hs : 3 ≤ ∑ x ∈ goodSet P A ρ, P.excess x) :
    noWaste P A ρ := by
  intro z hz hb y hy
  by_contra hn
  have hh : waste P A ρ z = 1 := ite_eq_left ⟨hb,y,hy,hn⟩
  have hu := single_le_sum (f:=waste P A ρ) (fun _ _ => Nat.zero_le _) hz
  unfold positive at h
  omega

end QGCT.Gap.PairTests.Isolation.ExactOr
