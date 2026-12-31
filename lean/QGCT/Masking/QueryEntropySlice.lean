module

public import QGCT.Masking.QueryEntropyCost

/-!
# Separating isolated entries from the remaining support

Use one shorter truth table per remaining bit to store each isolated
address. Exact checking of those bits avoids accepting any input
outside the prescribed support.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Entropy

open Interpolation

variable {k m n A : ℕ}

def table (S : Finset (BitString n)) : BooleanFunction n := fun x => decide (x ∈ S)

theorem isolate (W : Fin k → BitString m) (S : Finset (BitString (k+m))) :
    ∃ b r, table S = fun x => read W b r x || table (backlog W S) x := by
  let T := S \ backlog W S
  let e : T → BitString k := fun x => index W x.val
  have hi : Function.Injective e := by
    intro x y he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp x.property
    apply Subtype.ext
    by_contra hn
    exact hx' (mem_image.mpr ⟨(x.val,y.val),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx,(mem_sdiff.mp y.property).1,hn⟩,he⟩,rfl⟩)
  let b := fun u => decide (u ∈ T.image (index W))
  let r := Function.extend e (fun x => back k m x.val) (fun _ => origin m)
  have hr (x : BitString (k+m)) (hx : x ∈ T) : r (index W x) = back k m x :=
    hi.extend_apply (fun y => back k m y.val) (fun _ => origin m) ⟨x,hx⟩
  have ht (x : BitString (k+m)) : read W b r x = true ↔ x ∈ T := by
    simp only [read,b,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,fun hx => ⟨mem_image_of_mem _ hx,hr x hx⟩⟩
    rintro ⟨hh,hx⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    have hu : y = x := unique W he ((hr y hy).symm.trans (by rw [he]; exact hx))
    exact hu ▸ hy
  refine ⟨b,r,?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [table,Bool.or_eq_true,ht,decide_eq_true_eq]
  constructor
  · intro hx
    by_cases h : x ∈ backlog W S
    · exact Or.inr h
    exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩)
  rintro (hx|hx)
  · exact (mem_sdiff.mp hx).1
  obtain ⟨⟨y,z⟩,hy,rfl⟩ := mem_image.mp hx
  exact (mem_offDiag.mp (mem_filter.mp hy).1).1

theorem size_or (f g : BooleanFunction n) : size (fun x => f x || g x) ≤ size f + size g + 1 := by
  have hh (u : BooleanFunction n) : Synthesis interpretation (inputs n) {u} (size u) := by
    rw [size,← optimalPrice_singleton]
    exact pool_synthesis _ _
  exact ((hh f).or (hh g)).complexity_le

theorem reduce (S : Finset (BitString (k+m))) (hA : Dense A) (hs : 2 * #S ≤ 2^k) :
    ∃ R : Finset (BitString (k+m)), 2 * #R ≤ #S ∧
      k * size (table S) ≤ k * size (table R) + (m+1)*A*2^k + k*(32*(k+m+1)^2) := by
  obtain ⟨W,hW⟩ := halve S hs
  obtain ⟨b,r,hr⟩ := isolate W S
  refine ⟨_,hW,?_⟩
  rw [hr]
  have he := Nat.mul_le_mul_left k (size_or (read W b r) (table (backlog W S)))
  have hu : 2*(k*(6*(m+1)+4))+(m*6+2)+1 ≤ 32*(k+m+1)^2 := by
    nlinarith
  linarith only [Nat.mul_le_mul_left k hu,he,read_estimate hA W b r]

end Coherent.Entropy

end QGCT.Masking
