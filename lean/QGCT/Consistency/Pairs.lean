module

public import QGCT.Consistency.ManyBits

/-!
# A common pair of roots for every postprocessing of a given report

The positive and negative chosen at a tag give identical visible
bits. Whatever common Boolean answer is assigned to them, some
sublist inherits that answer incorrectly and violates an executable
deletion identity. The shorter answers are otherwise arbitrary.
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


structure Opposed (G : Word → BitString k) (tag : BitString r) (n : ℕ) (x y : Word) : Prop where
  left : InClass tag x
  right : InClass tag y
  size : x.length = n
  size' : y.length = n
  yes : x ∈ Prefix.sat.language
  no : y ∉ Prefix.sat.language
  equal : G x = G y

theorem opposed (tag : BitString r) (hc : cost G n < charge (n-extent r) k) :
    ∃ x y, Opposed G tag n x y := by
  by_contra hn
  apply hc.not_ge
  apply fixed_tag (tag := tag)
  intro x y hx hy hl hm he
  exact ⟨fun h => of_not_not fun hh => hn ⟨x,y,hx,hy,hl,hm,h,hh,he⟩,
    fun h => of_not_not fun hh => hn ⟨y,x,hy,hx,hm,hl,h,hh,he.symm⟩⟩

theorem Opposed.failure (h : Opposed G tag n x y) (hf : f x = f y) :
    ∃ u v w : Word, Clash (Master.language f) tag n u v w ∧ f u = f x ∧
      (u.Sublist x ∨ u.Sublist y) ∧ conflict u v w (f u) (f v) (f w) = true := by
  have hh : ∃ z, InClass tag z ∧ z.length = n ∧ ¬ Right (Master.language f) z ∧
      f z = f x ∧ (z = x ∨ z = y) := by
    by_cases he : Right (Master.language f) x
    · refine ⟨y,h.right,h.size',fun hy => h.no (hy.mp ?_),hf.symm,Or.inr rfl⟩
      change f y = true
      rw [←hf]
      exact he.mpr h.yes
    exact ⟨x,h.left,h.size,he,rfl,Or.inl rfl⟩
  obtain ⟨_,⟨z,rfl⟩,hl,he,ha,hh⟩ := hh
  obtain ⟨u,v,w,hc,hg,hs⟩ := propagate hl.le he
  refine ⟨u,v,w,hc,(Bool.eq_iff_iff.mpr hg).trans ha,?_,hc.run⟩
  rcases hh with hx|hy
  · left; rwa [←hx]
  right; rwa [←hy]

theorem universal (tag : BitString r) (hc : cost G n < charge (n-extent r) k) :
    ∃ x y, Opposed G tag n x y ∧ ∀ f : Word → Bool, f x = f y →
      ∃ u v w : Word, Clash (Master.language f) tag n u v w ∧ f u = f x ∧
      (u.Sublist x ∨ u.Sublist y) ∧ conflict u v w (f u) (f v) (f w) = true := by
  obtain ⟨x,y,h⟩ := opposed tag hc
  exact ⟨x,y,h,fun _ => h.failure⟩

theorem simultaneous (n : ℕ) (E : Finset Word) :
    ∃ V : Finset (BitString (totalTags n)), 2^(totalTags n) ≤ V.card+E.card ∧
      ∀ tag ∈ V, ∀ k ≤ amount n, ∀ G : Word → BitString k, cost G n < threshold n →
        ∃ x y, Opposed G tag n x y ∧ x ∉ E ∧ y ∉ E ∧
          ∀ f : Word → Bool, f x = f y →
            ∃ u v w : Word, Clash (Master.language f) tag n u v w ∧ f u = f x ∧
              (u.Sublist x ∨ u.Sublist y) ∧ u ∉ E ∧ v ∉ E ∧ w ∉ E ∧
              conflict u v w (f u) (f v) (f w) = true := by
  refine ⟨free E _,count E _,?_⟩
  intro tag ht k hk G hc
  have hu := (mem_filter.mp ht).2
  obtain ⟨x,y,h⟩ := opposed tag (hc.trans_le (margin hk))
  refine ⟨x,y,h,hu x h.left,hu y h.right,?_⟩
  intro f hf
  obtain ⟨u,v,w,hh,he,ha,hg⟩ := h.failure hf
  exact ⟨u,v,w,hh,he,ha,hu _ hh.first,hu _ hh.second,hu _ hh.third,hg⟩

end QGCT.Consistency.Signals
