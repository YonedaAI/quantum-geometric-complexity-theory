module

public import QGCT.Quantum.PulseRecover

/-!
# Directed recovery charges distinct gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    {S : Finset J} {a b : J → Bool}

variable {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (J → Bool) → Advice} {z : (J → Bool) → Fin C.size → Symbol}

/-- The data on S are determined by the given gate signals once the
complementary data are held fixed. -/
theorem recovery_cost {U : Finset (Fin C.size)}
    (hr : ∀ x y, (∀ i ∉ S, x i = y i) →
      (∀ g ∈ U, T.signal C g x = T.signal C g y) → x = y)
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    S.card*volume J ≤ h*volume J + cost z S U := by
  let u (x : J → Bool) : (↥(Sᶜ) → Bool) × (↥U → Symbol) :=
    (fun i => x i,fun g => z x g)
  have hu (x y) (hθ : θ x = θ y) (hxy : u x = u y) : x = y := by
    refine hr x y ?_ ?_
    · exact fun i hi => congrFun (congrArg Prod.fst hxy) ⟨i,mem_compl.mpr hi⟩
    exact fun g hg => hd x y hθ g (congrFun (congrArg Prod.snd hxy) ⟨g,hg⟩)
  refine fiber_charge u θ he hu (fun x i => ∑ g ∈ U, paid z x i g) ?_
  intro x i hi hn
  apply site_charge
  by_contra! hz
  apply hn
  apply Prod.ext
  · funext j
    exact flip_other _ (ne_of_mem_of_not_mem hi (mem_compl.mp j.property)).symm
  funext g
  exact hz g g.property

omit [Fintype Symbol] in
theorem layer_cost {U : ℕ → Finset (Fin C.size)}
    (hp : Set.PairwiseDisjoint (↑(range r) : Set ℕ) U)
    (hr : ∀ t < r, S.card*volume J ≤ h*volume J + cost z S (U t)) :
    r*(S.card*volume J) ≤ r*(h*volume J) + cost z S univ := by
  have hs := sum_le_sum (s:=range r) fun t ht => hr t (mem_range.mp ht)
  rw [sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_left (partition_cost hp z S) _)

omit [Fintype Symbol] in
theorem color_cost {b : ℕ} (c : J → Fin b)
    (hc : ∀ j, r*((S.filter fun i => c i = j).card*volume J) ≤
      r*(h*volume J) + cost z (S.filter fun i => c i = j) univ) :
    r*(S.card*volume J) ≤ b*(r*(h*volume J)) + ∑ g, influence z g := by
  have hs := sum_le_sum (s:=univ) fun j _ => hc j
  have ht : ∑ j, (S.filter fun i => c i = j).card = S.card := by
    simpa using sum_fiberwise S c (fun _ => (1:ℕ))
  rw [← mul_sum,← sum_mul,ht,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,cost_sum] at hs
  exact hs.trans (Nat.add_le_add_left (cost_total _ _) _)

theorem Split.charge (p : Split C T r S) (ht : t < r)
    (hc : C.Computes interpretation (single f)) (hp : Paired T)
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    S.card*volume J ≤ h*volume J + cost z S (shell C T S t) := by
  exact recovery_cost (fun _ _ => p.recover ht hc hp) hd he

theorem Split.load (p : Split C T r S)
    (hc : C.Computes interpretation (single f)) (hp : Paired T)
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    r*(S.card*volume J) ≤ r*(h*volume J) + cost z S univ := by
  have h₁ : Set.PairwiseDisjoint (↑(range r) : Set ℕ) (shell C T S) :=
    fun _ _ _ _ hn => disjoint_layers C _ hn
  exact layer_cost h₁ fun _ ht => p.charge ht hc hp hd he

def Palette (C : Circuit signature n 1) (T : Test f J) (r b : ℕ) (S : Finset J) :=
  ∃ c : J → Fin b, ∀ j, Split C T r (S.filter fun i => c i = j)

theorem Palette.load {b : ℕ} (p : Palette C T r b S)
    (hc : C.Computes interpretation (single f)) (hp : Paired T)
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    r*(S.card*volume J) ≤ b*(r*(h*volume J)) + ∑ g, influence z g := by
  obtain ⟨c,hc'⟩ := p
  exact color_cost c fun j => (hc' j).load hc hp hd he

end QGCT.Quantum.Pulse
