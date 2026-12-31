module

public import QGCT.Quantum.NonlinearRoots

/-!
# Connected groups have diameter bounded by multiplicity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

open scoped Classical

variable {V W : Type} {G : Venue V 6} {ν : V → W} {A : Finset V}
    {u v : V}

def Closed (G : Venue V 6) (ν : V → W) (A : Finset V) :=
  ∀ u ∈ A, ∀ v ∈ G.near u, ν u = ν v → v ∈ A

lemma Closed.same (h : Closed G ν A) (hu : u ∈ G.near v) (he : ν u = ν v) :
    u ∈ A ↔ v ∈ A :=
  ⟨fun e => h _ e _ (G.symm hu) he,fun e => h _ e _ hu he.symm⟩

def Connected (G : Venue V 6) (ν : V → W) :=
  ∀ A, Closed G ν A → ∀ u v, ν u = ν v → (u ∈ A ↔ v ∈ A)

variable [Fintype V] [DecidableEq W]

lemma Connected.clustered (h : Connected G ν) : Clustered G ν := by
  intro v w he
  let a := copiesAt ν v
  let B (t : ℕ) := (G.ball v t).filter fun u => ν u = ν v
  have hv (t) : v ∈ B t := mem_filter.mpr ⟨G.center _ _,rfl⟩
  by_contra hn
  have hc (t) (ht : t ≤ a) : t+1 ≤ (B t).card := by
    induction t with
    | zero => exact card_pos.mpr ⟨v,hv 0⟩
    | succ t ih =>
      apply (Nat.succ_le_succ (ih (Nat.le_of_succ_le ht))).trans
      apply card_lt_card
      refine ⟨fun u hu => mem_filter.mpr ⟨G.mono _ (Nat.le_succ _) (mem_filter.mp hu).1,
        (mem_filter.mp hu).2⟩,?_⟩
      intro he'
      have c : Closed G ν (B t) := by
        intro u hu z hz e
        obtain ⟨hb,eq⟩ := mem_filter.mp hu
        exact he' (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hb,hz⟩,e.symm.trans eq⟩)
      have hw := (h _ c v w he).mp (hv t)
      exact hn (G.mono _ (Nat.le_of_succ_le ht) (mem_filter.mp hw).1)
  have hb : (B a).card ≤ a :=
    card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  exact (Nat.not_succ_le_self a) ((hc a le_rfl).trans hb)


end QGCT.Quantum.Nonlinear
