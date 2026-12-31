module

public import QGCT.Cycles.SatCloudAlternation

/-!
# Closure of bounded raw interaction order under polynomial operations

A finite sum of order k interactions includes unrestricted affine forms,
and the order is subadditive under multiplication. All statements concern
one length slice at a time.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


section Additive
variable {I A : Type*} [Fintype I] [AddCommGroup A] {g h : Word → A}

theorem Low.family {a : I → Word → A} (ha : ∀ i, Local n k (a i))
    (he : ∀ x : Word, x.length = n → g x = ∑ i, a i x) : Low n k g := by
  let e := (Fintype.equivFin I).symm
  exact ⟨_,a ∘ e,fun i => ha _,fun x hx =>
    (he x hx).trans (e.sum_comp (fun i => a i x)).symm⟩

theorem Low.local_term (h : Local n k g) : Low n k g :=
  ⟨1,fun _ => g,fun _ => h,by simp⟩

theorem Low.constant (n k : ℕ) (a : A) : Low n k (fun _ => a) :=
  local_term ⟨∅,by simp,fun _ _ _ _ _ => rfl⟩

theorem Low.mono (h : Low n k g) (hk : k ≤ r) : Low n r g := by
  obtain ⟨t,a,ha,he⟩ := h
  refine ⟨t,a,fun i => ?_,he⟩
  obtain ⟨S,hs,ht⟩ := ha i
  exact ⟨S,hs.trans hk,ht⟩

theorem Low.congr (hg : Low n k g) (he : ∀ x : Word, x.length = n → h x = g x) :
    Low n k h := by
  obtain ⟨t,a,ha,hg⟩ := hg
  exact ⟨t,a,ha,fun x hx => (he x hx).trans (hg x hx)⟩

theorem Low.add (hg : Low n k g) (hh : Low n k h) :
    Low n k (fun x => g x + h x) := by
  obtain ⟨t,a,ha,eg⟩ := hg
  obtain ⟨s,b,hb,eh⟩ := hh
  refine family (a := Sum.elim a b) (fun i => ?_) (fun x hx => ?_)
  · cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  rw [Fintype.sum_sum_type,eg x hx,eh x hx]
  rfl

theorem Low.neg (hg : Low n k g) : Low n k (fun x => -g x) := by
  obtain ⟨t,a,ha,eg⟩ := hg
  refine family (a := fun i x => -a i x) (fun i => ?_) (fun x hx => ?_)
  · obtain ⟨S,hs,he⟩ := ha i
    exact ⟨S,hs,fun x y hx hy ht => congrArg Neg.neg (he x y hx hy ht)⟩
  rw [eg x hx,sum_neg_distrib]

theorem Low.sub (hg : Low n k g) (hh : Low n k h) :
    Low n k (fun x => g x - h x) := by
  simpa only [sub_eq_add_neg] using hg.add hh.neg

end Additive

section Product

variable {A : Type*} [Ring A] {g h : Word → A}

theorem Local.mul (hg : Local n k g) (hh : Local n r h) :
    Local n (k+r) (fun x => g x * h x) := by
  obtain ⟨S,hs,eg⟩ := hg
  obtain ⟨T,ht,eh⟩ := hh
  refine ⟨S ∪ T,(card_union_le ..).trans (Nat.add_le_add hs ht),fun x y hx hy he => ?_⟩
  dsimp only
  rw [eg x y hx hy (fun i hi => he i (mem_union_left _ hi)),
    eh x y hx hy (fun i hi => he i (mem_union_right _ hi))]

theorem Low.mul (hg : Low n k g) (hh : Low n r h) :
    Low n (k+r) (fun x => g x * h x) := by
  obtain ⟨t,a,ha,eg⟩ := hg
  obtain ⟨s,b,hb,eh⟩ := hh
  refine family (a := fun i : Fin t × Fin s => fun x => a i.1 x * b i.2 x)
    (fun i => (ha _).mul (hb _)) (fun x hx => ?_)
  simp only [eg x hx,eh x hx,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]

def embed (A : Type*) [Ring A] (b : Bool) : A := if b then 1 else 0

theorem embed_injective (A : Type*) [Ring A] [Nontrivial A] :
    Function.Injective (embed A) := by
  intro a b
  cases a <;> cases b <;> simp [embed]

theorem Low.branch (hg : Low n k g) (hh : Low n k h)
    (hf : Low n r (embed A ∘ f)) :
    Low n (r+k) (fun x => if f x then g x else h x) := by
  refine ((hf.mul (hg.sub hh)).add (hh.mono (Nat.le_add_left ..))).congr (fun x _ => ?_)
  cases he : f x <;> simp [embed,he]

end Product


end CloudGeometry

end QGCT.Cycles
