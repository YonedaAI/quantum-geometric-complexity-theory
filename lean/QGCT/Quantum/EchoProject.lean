module

public import QGCT.Quantum.EchoGroups

/-!
# Recovery from one projected shell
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

/-- A group with one value across all its occurrences is encoded only once.
Large groups enter the advice, and all remaining costs refer to actual groups. -/
theorem Crosses.front_cost (p : Crosses G X Y (fun x v => data x (ν v))) (L : ℕ)
    (ha : Away G X Y S r) (hd : Describes data θ f)
    (ht : t < r) (he : Fintype.card Advice ≤ 2^h) :
    S.card*volume I ≤ (h+(large ν L r).card)*volume I + cost f S (front G X ν L r S t) := by
  let A := front G X ν L r S t
  let B := large ν L r
  let e (x : I → Bool) : Advice × (↥B → Bool) := (θ x, fun w => data x w)
  have hh : Fintype.card (Advice × (↥B → Bool)) ≤ 2^(h+B.card) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul_right _ he
  refine decodable_cost (θ:=e) hh ?_
  intro x y heq hz
  refine p.recover ha (θ:=e) (f:=fun x v => data x (ν v))
    (fun _ _ _ _ e => e) ht heq ?_
  intro v hv
  by_cases hB : ν v ∈ B
  · exact congrFun (congrArg Prod.snd heq) ⟨ν v,hB⟩
  have hA : ν v ∈ A := mem_sdiff.mpr ⟨mem_image_of_mem _ hv,hB⟩
  exact hd x y (congrArg Prod.fst heq) _ (hz _ hA)

end QGCT.Quantum.Echo
