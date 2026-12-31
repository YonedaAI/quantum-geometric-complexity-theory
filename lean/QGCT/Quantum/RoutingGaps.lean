module

public import QGCT.Quantum.RoutingForced

/-!
# The triangular set of holes at a forced arc

A position p is in the overlap if it can replace the forced arc at
both ends of a two-cycle exchange. For any earlier and later positions
in this overlap, the crossed arc must be absent. Otherwise a three-arc
exchange gives a competing spanning cycle.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open scoped Classical

def gaps (A : Fin m → Fin m → Prop) (q : Fin m) := univ.filter (fun p => ¬ A p q)

def missing (A : Fin m → Fin m → Prop) (q : Fin m) := (gaps A q).card

def holes (A : Fin m → Fin m → Prop) := ∑ q, missing A q

@[simp] lemma mem_gaps : p ∈ gaps A q ↔ ¬A p q := by simp [gaps]

lemma missing_le : missing A q ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma holes_flip (A : Fin m → Fin m → Prop) : holes (flip A) = holes A := by
  simp only [holes,missing,gaps,card_filter,flip]
  rw [sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rfl

lemma holes_count (S : Finset (Fin (m*m))) :
    S.card+holes (relation S) = m*m := by
  rw [← holes_flip,← row_sum S,holes,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, m := by
      refine sum_congr rfl fun p _ => ?_
      have h : gaps (flip (relation S)) p = (heads S p)ᶜ := by
        ext q
        simp [relation,flip]
      rw [missing,h,card_add_card_compl,Fintype.card_fin]
    _ = _ := by simp

def overlap (A : Fin m → Fin m → Prop) (a b : Fin m) (π : Perm (Fin m)) :=
  (insert a (gaps A b ∪ (gaps (flip A) a).image π.symm))ᶜ

@[simp] lemma mem_overlap :
    p ∈ overlap A a b π ↔ p ≠ a ∧ A p b ∧ A a (π p) := by
  simp [overlap,Equiv.symm_apply_eq,flip]

lemma overlap_count :
    m ≤ (overlap A a b π).card + missing (flip A) a + missing A b + 1 := by
  have h := card_add_card_compl (insert a (gaps A b ∪ (gaps (flip A) a).image π.symm))
  rw [Fintype.card_fin] at h
  have := card_insert_le a (gaps A b ∪ (gaps (flip A) a).image π.symm)
  have := card_union_le (gaps A b) ((gaps (flip A) a).image π.symm)
  have : ((gaps (flip A) a).image π.symm).card ≤ (gaps (flip A) a).card := card_image_le
  unfold overlap missing
  omega

namespace Forced

variable (h : Forced A a b π) (o : Order π a)
include h

lemma earlier (hxa : x ≠ a) (hya : y ≠ a) (ha : A a (π x)) (hb : A y b)
    (hlt : o.pos x ≤ o.pos y) : ¬ A x (π y) := by
  rcases hlt.eq_or_lt with he|he
  · obtain rfl := o.inj he
    exact h.absent x hxa
  intro e
  obtain ⟨ρ,hρ,ra,rx,ry,hr⟩ := exchange o hxa hya he
  apply hxa
  apply π.injective
  rw [← ra,h.step]
  refine h.needed ρ hρ (fun p hp => ?_)
  by_cases hp₁ : p = a
  · rwa [hp₁,ra]
  by_cases hp₂ : p = x
  · rwa [hp₂,rx]
  by_cases hp₃ : p = y
  · rwa [hp₃,ry,h.step]
  exact False.elim (hp (hr p hp₁ hp₂ hp₃))

lemma triangular (hx : x ∈ overlap A a b π) (hy : y ∈ overlap A a b π)
    (hlt : o.pos x ≤ o.pos y) : ¬ A x (π y) := by
  obtain ⟨hxa,_,ha⟩ := mem_overlap.mp hx
  obtain ⟨hya,hb,_⟩ := mem_overlap.mp hy
  exact h.earlier o hxa hya ha hb hlt

lemma initial (hy : y ∈ overlap A a b π) :
    ((overlap A a b π).filter fun x => o.pos x ≤ o.pos y).card ≤ missing A (π y) := by
  exact card_le_card fun x hx => mem_gaps.mpr
    (h.triangular o (mem_filter.mp hx).1 hy (mem_filter.mp hx).2)

end Forced

end QGCT.Quantum.Routing
