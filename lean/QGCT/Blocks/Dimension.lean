module

public import QGCT.Blocks.Independence
public import QGCT.Blocks.Reduction

/-!
# Exact filtered dimension

Restriction to any complete set of representatives is faithful.
Each distinct scalar supports one copy of the full matrix algebra.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

variable {x : ℕ → ℝ} {r N : ℕ}

theorem fiber {A : Chain} (ha : A ∈ initial x N) {i j : ℕ} (he : x i = x j) :
    A i = A j := by
  unfold initial at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n,rfl⟩ := ha
    have hh (b : Fin 4) : axes x b i = axes x b j := by
      fin_cases b <;> simp [axes,J,B,he]
    change entry x n i = entry x n j
    simp only [entry,evaluate,he,hh]
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ha,hb]
  | smul _ _ _ ha => rw [Pi.smul_apply,Pi.smul_apply,ha]

def probe (x : ℕ → ℝ) (N : ℕ) (f : Fin r → ℕ) :
    initial x N →ₗ[ℂ] (Fin r → Spin) where
  toFun A i := A.val (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complete {f : Fin r → ℕ} (hc : ∀ j, ∃ i, x j = x (f i)) (N : ℕ) :
    Function.Injective (probe x N f) := by
  intro a b h
  apply Subtype.ext
  funext j
  obtain ⟨i,hi⟩ := hc j
  rw [fiber a.property hi,fiber b.property hi]
  exact congrFun h i

theorem limited {f : Fin r → ℕ} (hc : ∀ j, ∃ i, x j = x (f i)) (N : ℕ) :
    finrank ℂ (initial x N) ≤ 4 * r := by
  have h := LinearMap.finrank_le_finrank_of_injective (complete hc N)
  refine h.trans ?_
  rw [Module.finrank_pi_fintype]
  simp [Spin,Module.finrank_matrix,Nat.mul_comm]

theorem count (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) (hc : ∀ j, ∃ i, x j = x (f i))
    (N : ℕ) : finrank ℂ (initial x N) = min N (4*r) := by
  apply le_antisymm (le_min (initial_le x N) (limited hc N))
  have he := initial_eq h f hd (min_le_right N (4*r))
  exact he.ge.trans (Submodule.finrank_mono (nested x (min_le_left _ _)))

theorem dimension (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) (hc : ∀ j, ∃ i, x j = x (f i))
    (L : ℕ) : size (clocks x) L = min (2*L+1) (4*r) := by
  rw [size,clock_reduction h,count h f hd hc]

theorem maximal (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) {L : ℕ} (hl : 2*L+1 ≤ 4*r) :
    size (clocks x) L = 2*L+1 := by
  rw [size,clock_reduction h,initial_eq h f hd hl]

end QGCT.Blocks
