module

public import QGCT.Masking.QueryInterpolationCost

/-!
# Partial interpolation by a geometric sum of dense tables

A set of at most 2^k labelled inputs splits into isolated projected
addresses and at most half as many unresolved inputs. The isolated
part and the test selecting the second part each use a dense table
on k+1 variables. Lupanov's bound controls the geometric sum.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Interpolation

variable {n k A : ℕ} {S : Finset (BitString n)}

def Dense (A : ℕ) := ∀ j, ∀ f : BooleanFunction j, j * size f ≤ A * 2^j

def Fits (S : Finset (BitString n)) (f g : BooleanFunction n) := ∀ x ∈ S, g x = f x

theorem compressed {W : Fin k → BitString n} (h : Set.InjOn (project W) S)
    (f : BooleanFunction n) : ∃ g : BooleanFunction k, Fits S f (g ∘ project W) := by
  let e : S → BitString k := fun x => project W x.val
  have hi : Function.Injective e := fun x y he => Subtype.ext (h x.property y.property he)
  exact ⟨Function.extend e (fun x => f x.val) (fun _ => false),fun x hx =>
    hi.extend_apply (fun x => f x.val) (fun _ => false) ⟨x,hx⟩⟩

def allowance (n k A : ℕ) := 48*A*2^k + (k+2)^3*(40*(n+1))

theorem step {g b r : ℕ} (hr : (k+2)*r ≤ allowance n k A)
    (hg : (k+2)*g ≤ A*2^(k+2)) (hb : (k+2)*b ≤ A*2^(k+2)) :
    (k+1+2)*(2*((k+2)*(6*(n+1))+b)+((k+2)*(6*(n+1))+g)+r+4) ≤
      allowance n (k+1) A := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
  unfold allowance at hr ⊢
  rw [pow_succ]
  rw [pow_add] at hg hb
  linarith only [Nat.mul_le_mul_left (k+3) hr,Nat.mul_le_mul_left (k+3) hg,
    Nat.mul_le_mul_left (k+3) hb,Nat.zero_le ((36*k+12)*(A*2^k)),
    Nat.mul_le_mul_left ((k+3)*(k+2)) (show 4 ≤ (62*(k+2)+40)*(n+1) by nlinarith)]

theorem interpolate (hA : Dense A) (hS : #S ≤ 2^k) (f : BooleanFunction n) :
    ∃ g : BooleanFunction n, Fits S f g ∧ (k+2)*size g ≤ allowance n k A := by
  induction k generalizing S with
  | zero =>
    obtain ⟨W,hW⟩ := projected (k := 1) S (by norm_num at hS ⊢; nlinarith)
    obtain ⟨g,hg⟩ := compressed hW f
    refine ⟨_,hg,?_⟩
    have hh := (project_size (project W) g).trans (Nat.add_le_add_right (project_linear W) _)
    unfold allowance
    linarith only [hh,hA 1 g,Nat.zero_le A,Nat.zero_le n]
  | succ k ih =>
    obtain ⟨W,hW⟩ := reduce (k := k+2) S (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hS)
    obtain ⟨b,g,h⟩ := assemble S f W
    obtain ⟨r,hr,hc⟩ := ih (S := remaining S W) (by rw [pow_succ] at hS; omega)
    refine ⟨_,h r hr,?_⟩
    have hu (u : BooleanFunction (k+2)) :=
      (project_size (project W) u).trans (Nat.add_le_add_right (project_linear W) _)
    apply le_trans _ (step hc (hA _ g) (hA _ b))
    apply Nat.mul_le_mul_left
    exact (select_size (b ∘ project W) (g ∘ project W) r).trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (hu b)) (hu g)) _) _)

end Coherent.Interpolation

end QGCT.Masking
