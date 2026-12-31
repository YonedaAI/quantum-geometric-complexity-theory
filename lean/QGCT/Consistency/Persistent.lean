module

public import QGCT.Consistency.Edited

/-!
# Disjoint local contradictions at the improved gate threshold

A common set of untouched tags works for every shared output
map and every final decision. For each such map its opposed
roots can even be chosen before specifying the final decision.
The listed machines use their actual answers at all lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


open Cslib.Complexity.UniformDiagonalization
variable {G : Word → BitString k} {E : Finset Word} {tag : BitString r}

theorem failure (tag : BitString r)
    (hc : Centered.excess (Master.language f) n < charge (n-extent r) 1) :
    ∃ x y z, Clash (Master.language f) tag n x y z ∧ conflict x y z (f x) (f y) (f z) = true := by
  rw [←Signals.bit_cost] at hc
  obtain ⟨x,y,h⟩ := opposed tag hc
  obtain ⟨a,b,c,he,_,_,hh⟩ := h.failure (f := f) (congrFun h.equal 0)
  exact ⟨a,b,c,he,hh⟩

theorem simultaneous (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (Signals.totalTags n)), 2^(Signals.totalTags n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ k ≤ amount n, ∀ G : Word → BitString k, Signals.cost G n < threshold n →
        ∃ x y, Signals.Opposed G tag n x y ∧ x ∉ E ∧ y ∉ E ∧
          ∀ f : Word → Bool, f x = f y →
            ∃ u v w : Word, Clash (Master.language f) tag n u v w ∧ f u = f x ∧
              (u.Sublist x ∨ u.Sublist y) ∧ u ∉ E ∧ v ∉ E ∧ w ∉ E ∧
              conflict u v w (f u) (f v) (f w) = true := by
  refine ⟨Fragment.free E _,count E _,?_⟩
  intro tag ht k hk G hc
  have hu := (mem_filter.mp ht).2
  obtain ⟨x,y,h⟩ := opposed tag (hc.trans_le (margin hk))
  refine ⟨x,y,h,hu x h.left,hu y h.right,?_⟩
  intro f hf
  obtain ⟨u,v,w,hh,he,ha,hg⟩ := h.failure hf
  exact ⟨u,v,w,hh,he,ha,hu _ hh.first,hu _ hh.second,hu _ hh.third,hg⟩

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

theorem indexed (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (Signals.totalTags n)), 2^(Signals.totalTags n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ i, Centered.excess (Uniform.Search.base i) n < threshold n →
        ∃ x y z, Clash (Uniform.Search.base i) tag n x y z ∧ x ∉ E ∧ y ∉ E ∧ z ∉ E ∧
          conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  refine ⟨Fragment.free E _,count E _,?_⟩
  intro tag ht i hi
  have hu := (mem_filter.mp ht).2
  obtain ⟨x,y,z,hc,he⟩ := failure (n := n) (f := fun w => pIndexed (i,w)) tag
    (hi.trans_le (margin_one n))
  exact ⟨x,y,z,hc,hu _ hc.first,hu _ hc.second,hu _ hc.third,he⟩

end QGCT.Consistency.LocalBits
