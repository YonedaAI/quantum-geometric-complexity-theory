module

public import QGCT.Quantum.EchoProject

/-!
# Each projected residual is charged at most once
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

variable [Fintype W] [DecidableEq W] {ν : V → W}

variable [Fintype I] {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (I → Bool) → Advice} {f : (I → Bool) → W → Symbol}
    {data : (I → Bool) → W → Bool} {h : ℕ}

omit [Fintype Symbol] in
lemma projected_cost (hc : Clustered G ν)
    (hb : Apart G X S r) (hp : Clear G X (copiesAt ν) L r T S)
    (he : ∀ t ∈ T, t < r) (f : (I → Bool) → W → Symbol) :
    ∑ t ∈ T, cost f S (front G X ν L r S t) ≤ cost f S univ := by
  have hx : Set.PairwiseDisjoint (↑T : Set ℕ) (front G X ν L r S) := by
    intro s hs t ht hn
    rcases hn.lt_or_gt with h|h
    · exact fronts hc hb hp hs ht h (he _ ht)
    exact (fronts hc hb hp ht hs h (he _ hs)).symm
  exact partition_cost hx f S

theorem Crosses.separated (p : Crosses G X Y (fun x v => data x (ν v)))
    (hc : Clustered G ν) (ha : Away G X Y S r)
    (hb : Apart G X S r) (hp : Clear G X (copiesAt ν) L r T S)
    (hr : ∀ t ∈ T, t < r) (hd : Describes data θ f) (he : Fintype.card Advice ≤ 2^h) :
    T.card*(S.card*volume I) ≤ T.card*((h+(large ν L r).card)*volume I) + cost f S univ := by
  have hs := sum_le_sum (s:=T) fun t ht => p.front_cost L ha hd (hr _ ht) he
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_left (projected_cost hc hb hp hr f) _)

theorem Crosses.projected (p : Crosses G X Y (fun x v => data x (ν v)))
    (hc : Clustered G ν) (ha : Away G X Y S r)
    (hX : Function.Injective X) (hp : Clear G X (copiesAt ν) L r T S)
    (hr : ∀ t ∈ T, t < r) (hd : Describes data θ f) (he : Fintype.card Advice ≤ 2^h) :
    T.card*(S.card*volume I) ≤ Venue.palette 6 r*(T.card*((h+(large ν L r).card)*volume I))
      + ∑ w, influence f w := by
  exact aggregate (G:=G) (r:=r) hX fun U hu b =>
    p.separated hc (fun _ h => ha _ (hu h)) b (hp.subset hu) hr hd he

end QGCT.Quantum.Echo
