module

public import QGCT.Quantum.EchoSurface

/-!
# Summing shell costs with one charge per changed coordinate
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

variable [Fintype I] [Fintype Symbol] [Fintype Advice]

variable [Fintype V]

omit [Fintype Symbol] in
lemma cost_sum {W : Type} [Fintype W] [DecidableEq W] (S : Finset I)
    (f : (I → Bool) → V → Symbol) (c : I → W) :
    ∑ j, cost f (S.filter fun i => c i = j) univ = cost f S univ := by
  unfold cost
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_fiberwise S c _

def influence (f : (I → Bool) → V → Symbol) (v : V) :=
  ∑ x, ∑ i, paid f x i v

omit [Fintype Symbol] in
lemma cost_total (f : (I → Bool) → V → Symbol) (S : Finset I) :
    cost f S univ ≤ ∑ v, influence f v := by
  unfold cost influence
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun v x => ∑ i, paid f x i v)]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun v i => paid f x i v)]
  exact sum_le_sum_of_subset (subset_univ _)

omit [Fintype V] [Fintype Symbol] in
lemma aggregate {W : Type} [Fintype W] {z : (I → Bool) → W → Symbol} {q b : ℕ}
    (hi : Function.Injective L)
    (hb : ∀ U ⊆ S, Apart G L U r →
      q*(U.card*Fintype.card (I → Bool)) ≤ b + cost z U univ) :
    q*(S.card*Fintype.card (I → Bool)) ≤ Venue.palette d r*b + ∑ w, influence z w := by
  obtain ⟨c,hc⟩ := G.colors hi r S
  let T (j) := S.filter fun i => c i = j
  have h₁ (j) : Apart G L (T j) r := by
    intro i hi u hu ne
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact hc _ hi _ hu ne (hi'.trans hu'.symm)
  have hs := sum_le_sum (s:=univ) fun j _ => hb (T j) (filter_subset _ _) (h₁ j)
  have ht : ∑ j, (T j).card = S.card := by
    simpa [T] using sum_fiberwise S c (fun _ => (1:ℕ))
  rw [← mul_sum,← sum_mul,ht,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at hs
  unfold T at hs
  rw [cost_sum] at hs
  exact hs.trans (Nat.add_le_add_left (cost_total _ _) _)

/-- All choices of nonlinear dictionary and residual symbols are allowed.
The palette factor only multiplies the advice, never the local cost. -/
theorem Crosses.packing (p : Crosses G L R data) (a : Away G L R S r)
    (hi : Function.Injective L) (hd : Describes data θ f)
    (he : Fintype.card Advice ≤ 2^h) :
    r*(S.card*Fintype.card (I → Bool)) ≤
      Venue.palette d r*(r*(h*Fintype.card (I → Bool))) + ∑ v, influence f v := by
  exact aggregate hi (fun _ hs b => p.apart_cost (fun _ h => a _ (hs h)) b hd he)

end QGCT.Quantum.Echo
