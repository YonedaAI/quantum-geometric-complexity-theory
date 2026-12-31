module

public import QGCT.Quantum.SatRouteUnits
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.TaggedVolume
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Tagged permutation by cancellation on a two-list restriction

We use the selector identity from H. Zhou, Asymptotic Spectral Geometry
and the Complexity of Tensors, arXiv:2611.38525v3, Theorem 7.22.
The flag for an inactive request is one. Its payload remains in
place, so every live digit occurs exactly once.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

abbrev Row (h : ℕ) := Fin (2^h)
abbrev Ports (h : ℕ) := RoutingBit h ⊕ Row h
abbrev Table (h : ℕ) := Raw (2^h) (h+h+1)

/-- Both lists have 2^h records. Their bits are a selector flag, h
address bits and h payload bits. The source flags and destination
addresses are pinned. -/
def place (h : ℕ) : Ports h ↪ Table h where
  toFun
    | .inl (.tag i k) => (true,i,(Fin.castAdd h k).succ)
    | .inl (.input i k) => (true,i,(Fin.natAdd h k).succ)
    | .inl (.output j k) => (false,j,(Fin.natAdd h k).succ)
    | .inr j => (false,j,0)
  inj' := by
    rintro ((⟨i,k⟩|⟨i,k⟩|⟨i,k⟩)|i) ((⟨j,l⟩|⟨j,l⟩|⟨j,l⟩)|j) he <;>
      simp only [Prod.mk.injEq,Fin.succ_inj,(Fin.castAdd_injective _ _).eq_iff,
        (Fin.natAdd_injective _ _).eq_iff,Fin.castAdd_ne_natAdd,
        (Fin.castAdd_ne_natAdd _ _).symm,Fin.succ_ne_zero,(Fin.succ_ne_zero _).symm] at he <;>
      simp_all

def background (h : ℕ) : Table h → Bool := fun u =>
  if u.1 then false else
    Fin.cons (α:=fun _ => Bool) false
      (Fin.append ((BitString.equivFin h).symm u.2.1) (fun _ : Fin h => false)) u.2.2

def requests (z : RoutingBit h → Bool) (s : Row h → Bool) : Table h → Bool :=
  extend (place h) (Sum.elim z s) (background h)

def dest (z : RoutingBit h → Bool) (i : Row h) : Row h :=
  BitString.equivFin h fun k => z (.tag i k)

def record (v : Bool) (i : Row h) (x : BitString h) : BitString (h+h+1) :=
  Fin.cons v (Fin.append ((BitString.equivFin h).symm i) x)

lemma record_eq (r s : Bool) (i j : Row h) (x y : BitString h) :
    record r i x = record s j y ↔ r = s ∧ i = j ∧ x = y := by
  unfold record
  rw [Fin.cons_inj]
  change _ ∧ Fin.appendEquiv h h ((BitString.equivFin h).symm i,x) =
    Fin.appendEquiv h h ((BitString.equivFin h).symm j,y) ↔ _
  simp

variable (z : RoutingBit h → Bool) (s : Row h → Bool)

lemma requests_source (i : Row h) :
    item (requests z s) true i = record false (dest z i) (fun k => z (.input i k)) := by
  funext p
  refine Fin.cases ?_ (fun a => ?_) p
  · rw [item,requests,extend_apply']
    · simp [background,record]
    rintro ⟨(⟨j,k⟩|⟨j,k⟩|⟨j,k⟩)|j,hj⟩ <;> simp [place] at hj
  refine Fin.addCases ?_ ?_ a
  · intro k
    simp only [record,Fin.cons_succ,Fin.append_left,dest,Equiv.symm_apply_apply]
    exact (place h).injective.extend_apply (Sum.elim z s) (background h) (.inl (.tag i k))
  intro k
  simp only [record,Fin.cons_succ,Fin.append_right]
  exact (place h).injective.extend_apply (Sum.elim z s) (background h) (.inl (.input i k))

lemma requests_target (i : Row h) :
    item (requests z s) false i = record (s i) i (fun k => z (.output i k)) := by
  funext p
  refine Fin.cases ?_ (fun a => ?_) p
  · rw [record,Fin.cons_zero]
    exact (place h).injective.extend_apply (Sum.elim z s) (background h) (.inr i)
  refine Fin.addCases ?_ ?_ a
  · intro k
    rw [item,requests,extend_apply']
    · simp [background,record]
    rintro ⟨(⟨j,l⟩|⟨j,l⟩|⟨j,l⟩)|j,hj⟩ <;>
      simp only [place,Embedding.coeFn_mk,Prod.mk.injEq,Fin.succ_inj,
        (Fin.castAdd_ne_natAdd _ _).symm,(Fin.succ_ne_zero _).symm] at hj <;> simp_all
  intro k
  simp only [record,Fin.cons_succ,Fin.append_right]
  exact (place h).injective.extend_apply (Sum.elim z s) (background h) (.inl (.output i k))

def hit (j : Row h) :=
  ∃ i, dest z i = j ∧ ∀ k, z (.input i k) = z (.output j k)

lemma requests_iff : Apart (requests z s) ↔ ∀ j, hit z j → s j = true := by
  constructor
  · rintro ha j ⟨i,hi,hk⟩
    by_contra hn
    apply ha i j
    rw [requests_source,requests_target,record_eq]
    exact ⟨(Bool.eq_false_iff.mpr hn).symm,hi,funext hk⟩
  intro hs i j he
  rw [requests_source,requests_target,record_eq] at he
  exact Bool.false_ne_true (he.1.trans (hs j ⟨i,he.2.1,congrFun he.2.2⟩))

lemma hits_iff : (∀ j, hit z j) ↔ TaggedPermutation z := by
  change _ ↔ Bijective (dest z) ∧ ∀ i k, z (.input i k) = z (.output (dest z i) k)
  constructor
  · intro hh
    have hs : Surjective (dest z) := fun j => (hh j).imp fun _ h => h.1
    have hi := Finite.injective_iff_surjective.mpr hs
    refine ⟨⟨hi,hs⟩,fun i => ?_⟩
    obtain ⟨l,hl,hk⟩ := hh (dest z i)
    rw [hi hl] at hk
    exact hk
  rintro ⟨⟨_,hs⟩,hk⟩ j
  obtain ⟨i,rfl⟩ := hs j
  exact ⟨i,rfl,hk i⟩

variable {R : Type} [CommRing R]

def weight (_ : Row h) (b : Bool) : R := if b then 1 else -1

lemma factor_all {U : Type} [Fintype U] (p : U → Prop) [DecidablePred p] :
    (∏ j, if p j then (1:R) else 0) = if ∀ j, p j then 1 else 0 := by
  by_cases hp : ∀ j, p j
  · simp [hp]
  obtain ⟨j,hj⟩ := not_forall.mp hp
  rw [ite_eq_right hp]
  exact prod_eq_zero (mem_univ j) (by simp [hj])

/-- Signed selector cancellation. Each missing destination contributes
1−1, while a covered destination leaves only selector true. -/
theorem signed (R : Type) [CommRing R] :
    (∑ s : Row h → Bool, (∏ j, weight j (s j)) *
      (if Apart (requests z s) then (1:R) else 0)) =
      if TaggedPermutation z then 1 else 0 := by
  let f (j : Row h) (b : Bool) : R :=
    weight j b * (if hit z j → b = true then 1 else 0)
  calc
    _ = ∑ s : Row h → Bool, ∏ j, f j (s j) := by
      apply sum_congr rfl
      intro t _
      simp only [f,prod_mul_distrib,factor_all,requests_iff]
      congr 2
    _ = ∏ j, ∑ a : Bool, f j a := (Fintype.prod_sum f).symm
    _ = ∏ j, if hit z j then 1 else 0 := by
      apply prod_congr rfl
      intro j _
      by_cases hh : hit z j <;> simp [f,hh,weight]
    _ = _ := by simp only [factor_all,hits_iff]

end QGCT.Quantum.SatRoute
