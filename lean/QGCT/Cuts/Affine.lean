module

public import QGCT.Cuts.Axes

/-!
# An XOR family with short descriptions on rows of small projection rank
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

open Masking.Rigidity Masking.Noise

def pattern (U M : Finset (BitString n)) (x y : BitString n) :
    ↥(cutting (axes U x) M) → Bool := fun t => decide (y ∉ t.val)

def Fits (f : BooleanFunction n) (U M : Finset (BitString n)) (x : BitString n) :=
  ∃ (c : Bool) (w : ↥(cutting (axes U x) M) → Bool),
    ∀ y ∈ M, zs (f y) = zs c * test w (pattern U M x y)

theorem fits_const {f : BooleanFunction n} {c : Bool} (h : ∀ y ∈ M, f y = c) :
    Fits f U M x := by
  exact ⟨c,fun _ => false,fun y hy => by simp [test,h y hy]⟩

theorem one_probe {α : Type*} [Fintype α] [DecidableEq α] (t : α) (z : α → Bool) :
    test (fun a => decide (a = t)) z = zs (z t) := by
  unfold test
  rw [prod_eq_single t]
  · simp
  · intro b _ hb
    simp [hb]
  simp

theorem fits_lit (hM : M ⊆ U) (j : Fin n) : Fits (lit j) U M x := by
  by_cases hh : M ⊆ side U x j
  · exact fits_const (c := x j) fun _ h => (mem_filter.mp (hh h)).2
  let D : ↥(cutting (axes U x) M) :=
    ⟨side U x j,mem_filter.mpr ⟨axis_mem U x j,hh⟩⟩
  refine ⟨x j,fun a => decide (a = D),fun y hy => ?_⟩
  rw [one_probe]
  have he (a b : Bool) : zs a = zs b * zs (decide (a ≠ b)) := by
    cases a <;> cases b <;> decide
  simpa [pattern,D,side,hM hy,lit] using he (y j) (x j)

theorem fits_sum {f g : BooleanFunction n} (hf : Fits f U M x) (hg : Fits g U M x) :
    Fits (plus f g) U M x := by
  obtain ⟨a,u,hu⟩ := hf
  obtain ⟨b,w,hw⟩ := hg
  refine ⟨a ^^ b,fun t => u t ^^ w t,fun y hy => ?_⟩
  rw [plus,zs_xor,zs_xor,test_xor,hu y hy,hw y hy]
  ring

def affine (n : ℕ) : Code n where
  words := {f | ∀ U M : Finset (BitString n), M ⊆ U → ∀ x, Fits f U M x}
  zero _ _ _ _ := fits_const (c := false) fun _ _ => rfl
  closed hf hg U M h x := fits_sum (hf U M h x) (hg U M h x)

theorem inputs_affine : inputs n ⊆ (affine n).words := by
  rintro _ ⟨j,rfl⟩ U M hm x
  exact fits_lit hm j

end QGCT.Cuts
