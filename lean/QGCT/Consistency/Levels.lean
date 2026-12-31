module

public import QGCT.Consistency.Scale

/-!
# Common lengths for the three queries

A root has exactly 8d literal deletions available before only unit
clauses remain. Distinct suffixes sharing one of these levels give
pairwise disjoint tests with a common parent length and a common
child length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

theorem lower_clause (hc : Clean k n C) :
    delta n+1 ≤ (delimit (code C)).length := by
  cases C with
  | nil => exact (hc.1 rfl).elim
  | cons a s =>
    have hs := hc.2.2.2 a List.mem_cons_self
    rw [length_delimit,code_cons,List.length_append,token_length,hs,delta]
    omega

theorem lower_prefix (hc : ∀ C ∈ φ, Clean k n C) :
    φ.length*(delta n+1) ≤ (encCNF φ).length := by
  induction φ with
  | nil => simp
  | cons C φ ih =>
    rw [List.length_cons,Nat.succ_mul,clause_cons,List.length_append,Nat.add_comm]
    exact Nat.add_le_add (lower_clause (hc _ List.mem_cons_self))
      (ih (fun A ha => hc A (List.mem_cons_of_mem _ ha)))

def Tagged (p q : ℕ) (v : BitString d) (x : Word) :=
  Band 3 (raw d) (4*d+2) (Parity.length d p q) (suffix p q v) x

theorem Tagged.low (hx : Tagged p q v x) :
    Parity.length d p q ≤ x.length + (8*d)*delta (raw d) := by
  obtain ⟨φ,rfl,hj,hc,_⟩ := hx
  rw [concat,List.length_append,suffix_size]
  have hl := lower_prefix hc
  rw [hj] at hl
  have he : Parity.length d p q = ((4*d+2)*(delta (raw d)+1) +
      (gapLength p q + d*unitSize d)) + (8*d)*delta (raw d) := by
    unfold Parity.length Parity.cost unitSize linkSize delta
    ring
  exact he.le.trans (Nat.add_le_add_right (Nat.add_le_add_right hl _) _)

theorem Tagged.parent (hx : Tagged p q v x) (hy : Tagged p q v y)
    (he : y.length + delta (raw d) = x.length) :
    ∃ r < 8*d, x.length + r*delta (raw d) = Parity.length d p q := by
  obtain ⟨_,_,_,_,r,hr⟩ := hx
  refine ⟨r,?_,hr⟩
  have hb : r*delta (raw d) < (8*d)*delta (raw d) := by
    have := hy.low
    have hp : 0 < delta (raw d) := by unfold delta; omega
    omega
  exact Nat.lt_of_mul_lt_mul_right hb

variable {E : Finset Word} {r a' : ℕ}

def hits (G : Set Word) (E : Finset Word) (d p q r : ℕ) :=
  univ.filter (fun v : BitString d =>
    ∃ x y z : Word, Fault G 3 (raw d) (4*d+2) (Parity.length d p q) (suffix p q v) x y z ∧
      x ∉ E ∧ y ∉ E ∧ z ∉ E ∧ x.length + r*delta (raw d) = Parity.length d p q)

theorem levels :
    signals (calibrate G) E d p q ⊆
      (range (8*d)).biUnion (hits (calibrate G) E d p q) := by
  intro v hv
  obtain ⟨x,y,z,h,hx,hy,hz⟩ := (mem_filter.mp hv).2
  have hh := h.strict (calibrated G)
  obtain ⟨r,hr,he⟩ := Tagged.parent h.first h.second hh.2.2.2.2.2.1
  exact mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_filter.mpr
    ⟨mem_univ _,x,y,z,h,hx,hy,hz,he⟩⟩

theorem cluster (hh : 8*d*a' < (signals (calibrate G) E d p q).card) :
    ∃ r < 8*d, a' < (hits (calibrate G) E d p q r).card := by
  by_contra! he
  have hu := card_biUnion_le_card_mul (range (8*d)) (hits (calibrate G) E d p q) a'
    (fun r hr => he _ (mem_range.mp hr))
  rw [card_range] at hu
  exact hh.not_ge ((card_le_card levels).trans hu)


end Panel

end QGCT.Consistency
