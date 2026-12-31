module

public import QGCT.Quantum.EchoColors

/-!
# Each separating layer recovers the enclosed data
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V I : Type}
    {u v w : V} {i j : I} {r s t h d : ℕ}
    {A B : Finset V} {S T : Finset I}

open scoped Classical

variable {G : Venue V d} {L R : I → V}
    {data : (I → Bool) → V → Bool} {x y : I → Bool}
    {Advice Symbol : Type} {θ : (I → Bool) → Advice}
    {f : (I → Bool) → V → Symbol}

/-- Splicing two records on a cut that separates the endpoints of any
changed pair must encounter a local constraint with changes on both sides. -/
def Crosses (G : Venue V d) (L R : I → V) (data : (I → Bool) → V → Bool) :=
  ∀ x y, ∀ i, x i ≠ y i → ∀ A : Finset V, L i ∈ A → R i ∉ A →
    ∃ u ∈ A, ∃ v ∈ G.near u, v ∉ A ∧ data x u ≠ data y u ∧ data x v ≠ data y v

/-- Any description by global advice and a local residual. There is no
restriction on how either is computed. -/
def Describes (data : (I → Bool) → V → Bool) (θ : (I → Bool) → Advice)
    (f : (I → Bool) → V → Symbol) :=
  ∀ x y, θ x = θ y → ∀ v, f x v = f y v → data x v = data y v

def Away (G : Venue V d) (L R : I → V) (S : Finset I) (r : ℕ) :=
  ∀ i ∈ S, R i ∉ G.ball (L i) r

def surface (G : Venue V d) (L : I → V) (S : Finset I) (t : ℕ) :=
  S.biUnion fun i => G.shell (L i) t

lemma Crosses.recover (p : Crosses G L R data) (a : Away G L R S r)
    (hd : Describes data θ f) (ht : t < r) (he : θ x = θ y)
    (hy : ∀ v ∈ surface G L S t, f x v = f y v) :
    ∀ i ∈ S, x i = y i := by
  intro i hi
  by_contra hn
  obtain ⟨u,hu,v,hv,h,h₁,h₂⟩ := p x y i hn (G.ball (L i) t)
    (G.center _ _) (fun h => a i hi (G.mono _ ht.le h))
  exact h₂ (hd _ _ he v (hy v (mem_biUnion.mpr ⟨i,hi,
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hu,hv⟩,h⟩⟩)))

def Apart (G : Venue V d) (L : I → V) (S : Finset I) (r : ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (G.ball (L i) r) (G.ball (L j) r)

lemma Apart.distinct (p : Apart G L S r) (hs : s < r) (ht : t < r) (hn : s ≠ t) :
    Disjoint (surface G L S s) (surface G L S t) := by
  apply disjoint_left.mpr
  intro v h₁ h₂
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp h₁
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp h₂
  by_cases he : i = j
  · subst j
    rcases hn.lt_or_gt with h|h
    · exact disjoint_left.mp (G.separate h _) hu hv
    exact disjoint_left.mp (G.separate h _) hv hu
  exact disjoint_left.mp (p i hi j hj he) (G.inside hs _ hu) (G.inside ht _ hv)

end QGCT.Quantum.Echo
