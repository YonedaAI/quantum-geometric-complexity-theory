module

public import QGCT.Quantum.EchoRecord

/-!
# Influence survives arbitrary low-dimensional advice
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

def paid (f : (I → Bool) → V → Symbol) (x : I → Bool) (i : I) (v : V) : ℕ :=
  if f (flip x i) v = f x v then 0 else 1

def cost (f : (I → Bool) → V → Symbol) (S : Finset I) (A : Finset V) :=
  ∑ x, ∑ i ∈ S, ∑ v ∈ A, paid f x i v

omit [Fintype Symbol] [Fintype I] in
lemma site_charge (f : (I → Bool) → V → Symbol)
    (he : ∃ v ∈ A, f (flip x i) v ≠ f x v) :
    1 ≤ ∑ v ∈ A, paid f x i v := by
  obtain ⟨v,hv,h⟩ := he
  have h₁ : paid f x i v = 1 := by simp [paid,h]
  exact h₁ ▸ single_le_sum (f:=paid f x i) (fun _ _ => Nat.zero_le _) hv

lemma decodable_cost (he : Fintype.card Advice ≤ 2^h)
    (hd : ∀ x y, θ x = θ y → (∀ v ∈ A, f x v = f y v) → ∀ i ∈ S, x i = y i) :
    S.card*Fintype.card (I → Bool) ≤ h*Fintype.card (I → Bool) + cost f S A := by
  let u (x : I → Bool) : (↥(Sᶜ) → Bool) × (↥A → Symbol) :=
    (fun i => x i,fun v => f x v)
  have hc (x y) (hθ : θ x = θ y) (hu : u x = u y) : x = y := by
    funext i
    by_cases hi : i ∈ S
    · exact hd _ _ hθ (fun v hv => congrFun (congrArg Prod.snd hu) ⟨v,hv⟩) i hi
    exact congrFun (congrArg Prod.fst hu) ⟨i,mem_compl.mpr hi⟩
  refine fiber_charge u θ he hc (fun x i => ∑ v ∈ A, paid f x i v) ?_
  intro x i hi hn
  apply site_charge
  by_contra! hf
  apply hn
  apply Prod.ext
  · funext j
    exact flip_other _ (ne_of_mem_of_not_mem hi (mem_compl.mp j.property)).symm
  funext v
  exact hf v v.property

theorem Crosses.surface_cost (p : Crosses G L R data) (a : Away G L R S r)
    (hd : Describes data θ f) (ht : t < r) (he : Fintype.card Advice ≤ 2^h) :
    S.card*Fintype.card (I → Bool) ≤ h*Fintype.card (I → Bool) +
      cost f S (surface G L S t) := by
  exact decodable_cost he (fun _ _ => p.recover a hd ht)

omit [Fintype Symbol] in
lemma partition_cost [Fintype V] {T : Finset ℕ} {U : ℕ → Finset V}
    (hp : Set.PairwiseDisjoint (↑T : Set ℕ) U) (f : (I → Bool) → V → Symbol) (S : Finset I) :
    ∑ t ∈ T, cost f S (U t) ≤ cost f S univ := by
  unfold cost
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_biUnion hp]
  exact sum_le_sum_of_subset (subset_univ _)

omit [Fintype Symbol] in
lemma cost_disjoint (p : Apart G L S r) (f : (I → Bool) → V → Symbol) [Fintype V] :
    ∑ t ∈ range r, cost f S (surface G L S t) ≤ cost f S univ := by
  have hp : Set.PairwiseDisjoint (↑(range r) : Set ℕ) (surface G L S) :=
    fun _ hs _ ht ne => p.distinct (mem_range.mp hs) (mem_range.mp ht) ne
  exact partition_cost hp f S

theorem Crosses.apart_cost [Fintype V] (p : Crosses G L R data)
    (a : Away G L R S r) (b : Apart G L S r) (hd : Describes data θ f)
    (he : Fintype.card Advice ≤ 2^h) :
    r*(S.card*Fintype.card (I → Bool)) ≤ r*(h*Fintype.card (I → Bool)) + cost f S univ := by
  have hs := sum_le_sum (s:=range r) fun _ ht => p.surface_cost a hd (mem_range.mp ht) he
  rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_left (cost_disjoint b f) _)

end QGCT.Quantum.Echo
