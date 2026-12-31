module

public import QGCT.Gap.DenFace

/-!
# Tight multi-covers of a packing of edge-disjoint triples

At the integral packing bound each designated triangle must
receive exactly the common demand. No pair outside those
triangles may be used.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {u : Pairs n} {x y z : Fin n} {ι : Type} [Fintype ι]

def Marked (code : Fin n → Fin n → Option ι) (i : ι) (P : Face n) :=
  code P.x P.y = some i ∧ code P.y P.x = some i ∧
  code P.x P.z = some i ∧ code P.z P.x = some i ∧
  code P.y P.z = some i ∧ code P.z P.y = some i

variable {code : Fin n → Fin n → Option ι} {i j : ι} {P : Face n} {a : ι → Face n}

omit [Fintype ι] in
theorem Marked.hit (h : Marked code i P) (hd : Hit P.triple D) (he : D.val = {x,y}) :
    code x y = some i := by
  have hx : x ≠ y := by
    have := D.property
    rintro rfl
    simp [he] at this
  have hh := (P.side D).mp hd
  rw [he,pair_eq hx,pair_eq hx,pair_eq hx] at hh
  unfold Marked at h
  grind

structure Packing (code : Fin n → Fin n → Option ι) (a : ι → Face n) (F : Family n) : Prop where
  marked : ∀ i, Marked code i (a i)
  included : ∀ i, (a i).triple ∈ F

namespace Packing

variable (h : Packing code a F)
include h

omit [Fintype ι] in
theorem single (hi : Hit (a i).triple D) (hj : Hit (a j).triple D) : i = j := by
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp D.property
  exact Option.some.inj (((h.marked i).hit hi he).symm.trans ((h.marked j).hit hj he))

omit [Fintype ι] in
theorem injective : Function.Injective fun i => (a i).triple := by
  intro i j he
  change (a i).triple = (a j).triple at he
  let D : Pair n := ⟨{(a i).x,(a i).y},card_pair (a i).xy⟩
  have hi : Hit (a i).triple D := ((a i).side D).mpr (.inl rfl)
  exact h.single hi (by rwa [← he])

theorem count_one (D : Pair n) : (∑ i, multiplicity (a i).triple {D}) ≤ 1 := by
  simp only [multiplicity_one,sum_boole,Nat.cast_id]
  exact card_le_one.mpr fun _ hi _ hj => h.single (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem count_le (u : Pairs n) : (∑ i, multiplicity (a i).triple u) ≤ u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons D u ih =>
    rw [← Multiset.singleton_add,Multiset.card_add,Multiset.card_singleton]
    simp only [multiplicity_add,sum_add_distrib]
    exact Nat.add_le_add (h.count_one _) ih

theorem total_le (hu : Covers F N u) :
    N * Fintype.card ι ≤ ∑ i, multiplicity (a i).triple u := by
  simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm] using
    sum_le_sum (s:=univ) (fun i _ => hu _ (h.included i))

theorem limit (hu : Covers F N u) : N * Fintype.card ι ≤ u.card :=
  (h.total_le hu).trans (h.count_le u)

theorem tight (hu : Covers F N u) (he : u.card ≤ N * Fintype.card ι) (i : ι) :
    (a i).load u = N := by
  have hh := sum_eq_sum_iff_of_le (s:=univ) (fun j _ => hu _ (h.included j))
  have ht : ∑ j : ι, N = ∑ j, multiplicity (a j).triple u := by
    rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm]
    exact le_antisymm (h.total_le hu) ((h.count_le _).trans he)
  rw [← Face.count]
  exact ((hh.mp ht) i (mem_univ _)).symm

theorem absent (hu : Covers F N u) (he : u.card ≤ N * Fintype.card ι)
    (hn : code x y = none) : num u x y = 0 := by
  apply Multiset.countP_eq_zero.mpr
  intro D hd hx
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hd
  rw [hs] at hu he
  have ht := h.total_le hu
  have hm (i : ι) : ¬ Hit (a i).triple D := by
    intro hD
    have hh := hn.symm.trans ((h.marked i).hit hD hx)
    contradiction
  rw [← Multiset.singleton_add] at ht
  simp only [multiplicity_add,multiplicity_one,hm,ite_false,zero_add] at ht
  have hl := ht.trans (h.count_le _)
  rw [Multiset.card_cons] at he
  omega

end Packing

end QGCT.Gap.Cover.Separate
