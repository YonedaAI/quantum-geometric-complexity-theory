module

public import QGCT.Consistency.Pairs

/-!
# Executable failures for listed polynomial-time machines

The gate assumption concerns just a single input length.
No bound is imposed on any of the shorter answers used in
the actual conflict test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open Cslib.Complexity.UniformDiagonalization

theorem failure (tag : BitString r)
    (hc : Centered.excess (Master.language f) n < charge (n-extent r) 1) :
    ∃ x y z, Clash (Master.language f) tag n x y z ∧ conflict x y z (f x) (f y) (f z) = true := by
  rw [←bit_cost] at hc
  obtain ⟨x,y,h⟩ := opposed tag hc
  obtain ⟨a,b,c,he,_,_,hh⟩ := h.failure (f := f) (congrFun h.equal 0)
  exact ⟨a,b,c,he,hh⟩

theorem one_index (i n : ℕ) (hf : Centered.excess (Uniform.Search.base i) n < charge n 1) :
    ∃ x y z, x.length ≤ n ∧ y.length ≤ n ∧ z.length ≤ n ∧
      ((Thin x ∧ y = x ∧ z = x) ∨ Front x y z) ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  let tag : BitString 0 := fun _ => false
  let f (w : Word) := pIndexed (i,w)
  have he : Centered.excess (Master.language f) n < charge (n-extent 0) 1 := by
    rw [extent,zero_mul,Nat.sub_zero]
    exact hf
  obtain ⟨x,y,z,hc,hh⟩ := failure tag he
  obtain ⟨_,hx,_,hy,_,hz⟩ := hc.lengths
  exact ⟨x,y,z,hx,hy,hz,hc.shape,hh⟩

theorem margin_one (n : ℕ) : threshold n ≤ charge (n-extent (totalTags n)) 1 := by
  by_cases ha : 1 ≤ amount n
  · exact margin ha
  have hg : totalTags n = 0 := by unfold totalTags; omega
  rw [hg,extent,zero_mul,Nat.sub_zero]
  unfold threshold charge
  omega

theorem indexed (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (totalTags n)), 2^(totalTags n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ i, Centered.excess (Uniform.Search.base i) n < threshold n →
        ∃ x y z, Clash (Uniform.Search.base i) tag n x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧
          conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  refine ⟨free E _,count E _,?_⟩
  intro tag ht i hi
  have hu := (mem_filter.mp ht).2
  obtain ⟨x,y,z,hc,he⟩ := failure (n := n) (f := fun w => pIndexed (i,w)) tag
    (hi.trans_le (margin_one n))
  exact ⟨x,y,z,hc,hu _ hc.first,hu _ hc.second,hu _ hc.third,he⟩

end QGCT.Consistency.Signals
