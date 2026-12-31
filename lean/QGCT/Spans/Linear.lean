module

public import QGCT.Spans.Sparse

/-!
# Linear wires and representations without duplicate projection traces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

theorem cancel_left (f g : BooleanFunction n) : plus f (plus f g) = g := by
  rw [plus_comm,plus_comm f g,cancel]

theorem zero_left (f : BooleanFunction n) : plus (fun _ => false) f = f := by
  funext x
  simp [plus]

theorem toggle (i : Fin n) (A : Finset (Fin n)) :
    ∃ B, bundle B = plus (lit i) (bundle A) := by
  by_cases hi : i ∈ A
  · refine ⟨A.erase i,?_⟩
    conv_rhs =>
      rw [← insert_erase hi,bundle_insert (notMem_erase _ _),cancel_left]
  exact ⟨_,bundle_insert hi⟩

def linear (n : ℕ) : Code n where
  words := Set.range bundle
  zero := ⟨∅,bundle_empty⟩
  closed := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    induction A using Finset.induction_on with
    | empty => rw [bundle_empty,zero_left]; exact ⟨_,rfl⟩
    | @insert i A hi ih =>
      obtain ⟨E,he⟩ := ih
      rw [bundle_insert hi,plus_assoc,← he]
      exact toggle i E

theorem basic (i : Fin n) : lit i ∈ (linear n).words := ⟨_,bundle_single i⟩

theorem projected (n : ℕ) : inputs n ⊆ (linear n).words := by
  rintro _ ⟨i,rfl⟩
  exact basic i

theorem everywhere (h : (outside C R).card = 0) {g : BooleanFunction n} (hg : g ∈ (linear n).words) :
    C.Fits R g := by
  obtain ⟨A,rfl⟩ := hg
  refine internal fun i _ => ?_
  exact of_not_not ((outside_mem i).not.mp (by rw [card_eq_zero.mp h]; simp))

theorem compact (R : Finset (BitString n)) {g : BooleanFunction n}
    (hg : g ∈ (linear n).words) :
    ∃ A : Finset (Fin n), Match R (bundle A) g ∧
      ∀ i ∈ A, ∀ j ∈ A, Match R (lit i) (lit j) → i = j := by
  let F := univ.filter fun A : Finset (Fin n) => Match R (bundle A) g
  have hn : F.Nonempty := by
    obtain ⟨A,ha⟩ := hg
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,fun _ _ => by rw [ha]⟩⟩
  obtain ⟨A,hA,hm⟩ := F.exists_min_image card hn
  have he := (mem_filter.mp hA).2
  refine ⟨A,he,?_⟩
  intro i hi j hj hh
  by_contra h
  have hu : j ∈ A.erase i := mem_erase.mpr ⟨Ne.symm h,hj⟩
  have ht : (A.erase i).erase j ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,fun x hx => ?_⟩
    have hb : bundle A = plus (lit i) (plus (lit j) (bundle ((A.erase i).erase j))) := by
      rw [← bundle_insert (notMem_erase j (A.erase i)),insert_erase hu,
        ← bundle_insert (notMem_erase i A),insert_erase hi]
    have hy := he x hx
    rw [hb] at hy
    simpa [plus,hh x hx] using hy
  exact (not_le.mpr ((card_erase_lt_of_mem hu).trans (card_erase_lt_of_mem hi))) (hm _ ht)

end QGCT.Spans
