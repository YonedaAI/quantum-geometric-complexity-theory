module

public import QGCT.Quantum.NonlinearCluster

/-!
# Projecting site data to a bounded alphabet on connected groups
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

variable [Fintype W] [DecidableEq W] {ν : V → W}

variable [Fintype I] {Advice Z : Type} [Fintype Advice] [Fintype Z]
    {θ : (I → Bool) → Advice} {f : (I → Bool) → W → Z}
    {data : (I → Bool) → V → Bool} {h ℓ : ℕ}

lemma front_cost (p : Crosses G X Y data) (L : ℕ)
    (ha : Away G X Y S r) (hd : Describes data θ (fun x v => f x (ν v)))
    (ht : t < r) (he : Fintype.card Advice ≤ 2^h) (hz : Fintype.card Z ≤ 2^ℓ) :
    S.card*volume I ≤ (h+ℓ*(large ν L r).card)*volume I + cost f S (front G X ν L r S t) := by
  let A := front G X ν L r S t
  let B := large ν L r
  let e (x : I → Bool) : Advice × (↥B → Z) := (θ x, fun w => f x w)
  have hh : Fintype.card (Advice × (↥B → Z)) ≤ 2^(h+ℓ*B.card) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,pow_add,pow_mul]
    exact Nat.mul_le_mul he (Nat.pow_le_pow_left hz _)
  refine decodable_cost (θ:=e) hh ?_
  intro x y heq hA
  refine p.recover ha hd ht (congrArg Prod.fst heq) ?_
  intro v hv
  by_cases hB : ν v ∈ B
  · exact congrFun (congrArg Prod.snd heq) ⟨ν v,hB⟩
  exact hA _ (show ν v ∈ A from mem_sdiff.mpr ⟨mem_image_of_mem _ hv,hB⟩)

lemma separated (p : Crosses G X Y data)
    (hc : Clustered G ν) (ha : Away G X Y S r)
    (hb : Apart G X S r) (hp : Clear G X (copiesAt ν) L r T S)
    (hr : ∀ t ∈ T, t < r) (hd : Describes data θ (fun x v => f x (ν v)))
    (he : Fintype.card Advice ≤ 2^h) (hz : Fintype.card Z ≤ 2^ℓ) :
    T.card*(S.card*volume I) ≤ T.card*((h+ℓ*(large ν L r).card)*volume I) + cost f S univ := by
  have hs := sum_le_sum (s:=T) fun t ht => front_cost p L ha hd (hr _ ht) he hz
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_left (projected_cost hc hb hp hr f) _)

lemma projected (p : Crosses G X Y data)
    (hc : Clustered G ν) (ha : Away G X Y S r)
    (hX : Function.Injective X) (hp : Clear G X (copiesAt ν) L r T S)
    (hr : ∀ t ∈ T, t < r) (hd : Describes data θ (fun x v => f x (ν v)))
    (he : Fintype.card Advice ≤ 2^h) (hz : Fintype.card Z ≤ 2^ℓ) :
    T.card*(S.card*volume I) ≤ Venue.palette 6 r*(T.card*((h+ℓ*(large ν L r).card)*volume I))
      + ∑ w, influence f w :=
  aggregate (G:=G) (r:=r) hX fun _ hu b =>
    separated p hc (fun _ h => ha _ (hu h)) b (hp.subset hu) hr hd he hz


end QGCT.Quantum.Nonlinear
