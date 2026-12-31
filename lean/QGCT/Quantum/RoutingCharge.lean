module

public import QGCT.Quantum.RoutingInterlace

/-!
# Missing entries charged to the overlap

For each non-root position only two paired substitutions can avoid a charge. Every other ordered pair consumes a missing entry in the row or column indexed by the overlap position.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open scoped Classical

def loss (A : Fin m → Fin m → Prop) (π : Perm (Fin m)) (x : Fin m) :=
  missing (flip A) x + missing A (π x)

lemma total_loss (A : Fin m → Fin m → Prop) (π : Perm (Fin m)) :
    ∑ x, loss A π x = 2*holes A := by
  simp only [loss,sum_add_distrib,Equiv.sum_comp]
  exact (congrArg (· + holes A) (holes_flip A)).trans (two_mul _).symm

lemma loss_cover (A : Fin m → Fin m → Prop) (π : Perm (Fin m)) (P : Finset (Fin m))
    (y : Fin m) (hy : ¬ A y (π y)) : P.card+1 ≤ loss A π y + (P.filter fun x => paired A π x y).card := by
  let L := gaps A (π y)
  let R := (gaps (flip A) y).image π.symm
  let W := P.filter fun x => paired A π x y
  have sub : P ⊆ L ∪ R ∪ W := by
    intro x hx
    simp only [L,R,W,mem_union,mem_gaps,mem_filter,hx,true_and]
    by_cases e : A x (π y)
    · by_cases d : A y (π x)
      · exact .inr ⟨e,d⟩
      exact .inl (.inr (mem_image.mpr ⟨π x,mem_gaps.mpr d,π.symm_apply_apply x⟩))
    exact .inl (.inl e)
  have := card_le_card sub
  have := card_union_le (L ∪ R) W
  have := card_union_add_card_inter L R
  have : 0 < (L ∩ R).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_gaps.mpr hy,
    mem_image.mpr ⟨π y,mem_gaps.mpr hy,π.symm_apply_apply y⟩⟩⟩
  have : R.card ≤ (gaps (flip A) y).card := card_image_le
  change P.card+1 ≤ (gaps (flip A) y).card + L.card + W.card
  omega

lemma paired_sum (A : Fin m → Fin m → Prop) (π : Perm (Fin m))
    (P T : Finset (Fin m)) :
    ∑ y ∈ T, (P.filter fun x => paired A π x y).card =
    ∑ x ∈ P, (T.filter (paired A π x)).card := by
  simp only [card_filter]
  rw [sum_comm]

/-- The missing row and column counts on the overlap cover a full
rectangle, with the help of the deficits at the addressed position. -/
theorem Forced.charge (h : Forced A a b π)
    (P : Finset (Fin m)) (hP : a ∉ P) :
    (overlap A a b π).card*(P.card+1) ≤
    (∑ y ∈ overlap A a b π, loss A π y) + loss A π a := by
  obtain ⟨o⟩ := order h.tour a
  let T := overlap A a b π
  have ht : ∑ x ∈ P, (T.filter (paired A π x)).card ≤ loss A π a := by
    let cost := fun x => (if ¬ A x b then 1 else 0) + (if ¬ A a (π x) then 1 else 0)
    calc
      _ ≤ ∑ x ∈ P, cost x := by
        exact sum_le_sum fun x hx => h.paired_deficit o fun e => hP (e ▸ hx)
      _ ≤ ∑ x, cost x := sum_le_sum_of_subset (subset_univ P)
      _ = loss A π a := by
        unfold cost loss
        rw [sum_add_distrib,h.step,add_comm]
        congr 1
        · rw [Equiv.sum_comp π (fun q => if ¬ A a q then 1 else 0)]
          exact (card_filter (fun q => ¬ A a q) univ).symm
        exact (card_filter (fun x => ¬ A x b) univ).symm
  have hu := sum_le_sum (s := T) (fun y hy => loss_cover A π P y
    (h.absent y (mem_overlap.mp hy).1))
  rw [sum_const,smul_eq_mul,sum_add_distrib,paired_sum] at hu
  exact hu.trans (Nat.add_le_add_left ht _)

end QGCT.Quantum.Routing
