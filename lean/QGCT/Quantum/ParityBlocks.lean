module

public import QGCT.Quantum.ParityOrder

/-!
# Disjoint intervals at the earlier endpoints
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {f : BooleanFunction n} {T : Test f J}
    {i j : J} {a b : J → Bool} {S : Finset J}

def Wide (T : Test f J) (d : ℕ) (i : J) := (early T i).val+d ≤ (late T i).val

def Blocks (T : Test f J) (d : ℕ) (S : Finset J) :=
  (∀ i ∈ S, Wide T d i) ∧ ∀ i ∈ S, ∀ j ∈ S,
    (early T i).val < (early T j).val → (early T i).val+d ≤ (early T j).val

def residue (T : Test f J) (d : ℕ) [NeZero d] (i : J) :=
  Fin.ofNat d (early T i).val

lemma blocks [NeZero d] (hw : ∀ i ∈ S, Wide T d i) (u : Fin d) :
    Blocks T d (S.filter fun i => residue T d i = u) := by
  refine ⟨fun i hi => hw i (mem_filter.mp hi).1,?_⟩
  intro i hi j hj h
  have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hm : Nat.ModEq d (early T i).val (early T j).val := congrArg Fin.val he
  have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hm.dvd'
  omega

lemma Wide.inside (hw : Wide T d i) (ht : t < d) : (early T i).val+t < n := by
  unfold Wide at hw
  omega

lemma endpoints (T : Test f J) (i : J) (u : Fin n)
    (hu : T.left i = u ∨ T.right i = u) : u = early T i ∨ u = late T i := by
  rcases order T i with h|h <;> rw [h.1,h.2] <;> grind

lemma Blocks.before (p : Blocks T d S) (hp : Pulse.Paired T) (hr : Function.Injective T.right)
    (hi : i ∈ S) (ht : t < d) (hs : ∀ j ∉ S, a j = b j)
    (hmin : ∀ j ∈ S, a j ≠ b j → (early T i).val ≤ (early T j).val) :
    ∀ u : Fin n, u.val < (early T i).val+t+1 → u ≠ early T i → T.row a u = T.row b u := by
  intro u hu hne
  by_contra h
  obtain ⟨j,hj,he⟩ := hp.2 a b u h
  have hm : j ∈ S := by_contra fun e => hj (hs _ e)
  have h₁ := hmin j hm hj
  rcases h₁.eq_or_lt with h₁|h₁
  · obtain rfl := early_inj hp hr (Fin.ext h₁)
    have := (endpoints T _ _ he).resolve_left hne
    have := p.1 _ hi
    unfold Wide at this
    omega
  have := p.2 _ hi _ hm h₁
  rcases endpoints T _ _ he with h|h
  · omega
  have ht' := p.1 _ hm
  unfold Wide at ht'
  omega

end QGCT.Quantum.Parity
