module

public import QGCT.Quantum.UniversalGate

/-!
# One changing argument is visible in a bucket parity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

variable [DecidableEq X] {S : Finset X}

def parity (F : X → Signal n) (S : Finset X) : Signal n :=
  fun x => decide ((∑ i ∈ S, (F i x).toNat) % 2 = 1)

lemma parity_insert {i : X} (hi : i ∉ S) :
    parity F (insert i S) = plus (F i) (parity F S) := by
  funext x
  simp only [parity,plus,sum_insert hi]
  cases e : F i x <;> simp
  apply Bool.eq_iff_iff.mpr
  simp
  omega

omit [DecidableEq X] in
lemma parity_equal (he : ∀ i ∈ S, F i x = F i y) : parity F S x = parity F S y := by
  have hh : (∑ i ∈ S, (F i x).toNat) = ∑ i ∈ S, (F i y).toNat :=
    sum_congr rfl fun i hi => congrArg Bool.toNat (he i hi)
  rw [parity,parity,hh]

lemma parity_one (he : (S.filter fun i => F i x ≠ F i y).card = 1) :
    parity F S x ≠ parity F S y := by
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have hv (j) : j ∈ S ∧ F j x ≠ F j y ↔ j = i := by
    simpa only [mem_filter,mem_singleton] using (show j ∈ (S.filter fun i => F i x ≠ F i y) ↔ j ∈ ({i} : Finset X) from by rw [hi])
  obtain ⟨hs,hne⟩ := (hv i).mpr rfl
  have ht : parity F (S.erase i) x = parity F (S.erase i) y :=
    parity_equal fun j hj => by_contra fun h =>
      (mem_erase.mp hj).1 ((hv j).mp ⟨(mem_erase.mp hj).2,h⟩)
  have eq : parity F S = plus (F i) (parity F (S.erase i)) := by
    simpa only [insert_erase hs] using
      (parity_insert (F:=F) (S:=S.erase i) (notMem_erase i S))
  rw [eq,plus,plus,ht]
  exact mt Bool.xor_left_inj.mp hne

lemma parity_build (hp : Produces p F) (S : Finset X) :
    ∃ l, ∃ q : Program signature n l, Extends p q ∧ l ≤ k+(4*S.card+1) ∧
      Available q (parity F S) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨q,e,hq⟩ := constant p
    exact ⟨_,q,e,by simp,by rw [show parity F ∅ = (fun _ => false) from by funext x; simp [parity]]; exact hq⟩
  | @insert i S hi ih =>
    obtain ⟨l,q,e,hl,hq⟩ := ih
    obtain ⟨r,hr,hg⟩ := add_gate (e.keep (hp i)) hq
    exact ⟨_,r,e.trans hr,by rw [card_insert_of_notMem hi];omega,by rw [parity_insert hi];exact hg⟩


end QGCT.Quantum.Universal
