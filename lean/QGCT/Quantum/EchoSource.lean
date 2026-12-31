module

public import QGCT.Quantum.EchoSplice
public import QGCT.Quantum.EchoPacking

/-!
# Paired rejections impose an influence budget on arbitrary DAGs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}

/-- The diagonal inputs reject. A crossing of different data
at a pair of designated sites forces one of the two mixtures to accept. -/
structure Test (f : BooleanFunction n) (J : Type) where
  left : J → Fin n
  right : J → Fin n
  row : (J → Bool) → BitString n
  inj : Function.Injective left
  rejects : ∀ x, f (row x) = false
  crosses : ∀ x y, ∀ i, x i ≠ y i → ∀ D : Finset (Fin n), left i ∈ D → right i ∉ D →
    f (mix D (row x) (row y)) = true ∨ f (mix D (row y) (row x)) = true

namespace Test

variable (T : Test f J) (C : Circuit signature n 1)

def records (x : J → Bool) := value C (T.row x)

def Far (S : Finset J) (r : ℕ) :=
  Away (venue C) (raw C ∘ T.left) (raw C ∘ T.right) S r

omit [Fintype J] in
theorem crossing (hc : C.Computes interpretation (single f)) :
    Crosses (venue C) (raw C ∘ T.left) (raw C ∘ T.right) (T.records C) := by
  intro x y i hi A h₁ h₂
  by_contra hn
  have p : Coherent C A (T.row x) (T.row y) := by
    intro u hu v hv h₃ h₄
    exact by_contra fun h => hn ⟨u,hu,v,hv,h,h₃,h₄⟩
  have hm : T.left i ∈ splitAt C A := mem_filter.mpr ⟨mem_univ _,h₁⟩
  have hm' : T.right i ∉ splitAt C A := fun e => h₂ (mem_filter.mp e).2
  rcases T.crosses x y i hi _ hm hm' with he|he
  · exact Bool.false_ne_true ((p.reject hc (T.rejects _) (T.rejects _)).symm.trans he)
  exact Bool.false_ne_true ((p.swap.reject hc (T.rejects _) (T.rejects _)).symm.trans he)

theorem load {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (J → Bool) → Advice} {z : (J → Bool) → Site C → Symbol}
    (hc : C.Computes interpretation (single f)) (hs : T.Far C S r)
    (hd : Describes (T.records C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    r*(S.card*Fintype.card (J → Bool)) ≤
      Venue.palette 6 r*(r*(h*Fintype.card (J → Bool))) + ∑ v, influence z v :=
  (T.crossing C hc).packing hs ((raw_inj C).comp T.inj) hd he

end Test

end QGCT.Quantum.Echo
