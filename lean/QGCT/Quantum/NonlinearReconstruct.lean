module

public import QGCT.Quantum.NonlinearDecode

/-!
# Entropy of the common record in the connected-group argument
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

lemma priced_front (p : Crosses G X Y data) (L : ℕ)
    (ha : Away G X Y S r) (hd : Describes data θ (fun x v => f x (ν v)))
    (ht : t < r) (he : Price θ h) (hz : Fintype.card Z ≤ 2^ℓ) :
    S.card*volume I ≤ (h+ℓ*(large ν L r).card)*volume I + cost f S (front G X ν L r S t) := by
  let B := large ν L r
  have hh : Fintype.card (↥B → Z) ≤ 2^(ℓ*B.card) := by
    rw [Fintype.card_fun,Fintype.card_coe,pow_mul]
    exact Nat.pow_le_pow_left hz _
  refine (he.append (fun x (w : ↥B) => f x w) hh).decodable ?_
  intro x y heq hA
  refine p.recover ha hd ht (congrArg Prod.fst heq) ?_
  intro v hv
  by_cases hB : ν v ∈ B
  · exact congrFun (congrArg Prod.snd heq) ⟨ν v,hB⟩
  exact hA _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hv,hB⟩)

lemma priced_projected (p : Crosses G X Y data)
    (hc : Clustered G ν) (ha : Away G X Y S r)
    (hX : Function.Injective X) (hp : Clear G X (copiesAt ν) L r T S)
    (hr : ∀ t ∈ T, t < r) (hd : Describes data θ (fun x v => f x (ν v)))
    (he : Price θ h) (hz : Fintype.card Z ≤ 2^ℓ) :
    T.card*(S.card*volume I) ≤ Venue.palette 6 r*(T.card*((h+ℓ*(large ν L r).card)*volume I))
      + ∑ w, influence f w := by
  apply aggregate (G:=G) (r:=r) hX
  intro U hu b
  have ha' : Away G X Y U r := fun _ e => ha _ (hu e)
  have hs := sum_le_sum (s:=T) fun t ht => priced_front p L ha' hd (hr _ ht) he hz
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_left (projected_cost hc b (hp.subset hu) hr f) _)


end QGCT.Quantum.Nonlinear
