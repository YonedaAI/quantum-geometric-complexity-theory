module

public import QGCT.Control.Centralizer
public import QGCT.Control.Dense

/-!
# Controllability from a nonreturning word and a noncommuting gate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

variable {S : Submonoid Spin} {W T : Spin} {k : ℕ}

theorem universal (hc : IsClosed (S : Set Spin))
    (hw : W ∈ S) (hn : ¬ Returns W) (hk : 0 < k) (hs : Special (W ^ k))
    (ht : T ∈ S) (hi : Tᴴ ∈ S) (hu : Tᴴ * T = 1)
    (htr : T.trace ≠ 0) (hm : T * W ≠ W * T) : Universal S := by
  obtain ⟨Q,z,hz,he⟩ := eigenbasis hs
  let f := switch Q
  let H := S.comap (switch (star Q))
  have mem (A : Spin) (h : A ∈ S) : f A ∈ H := by
    change switch (star Q) (switch Q A) ∈ S
    rwa [restore]
  have nn : ¬ Returns (axis z) := by
    rintro ⟨n,hp,h⟩
    apply hn
    refine ⟨k*n,mul_pos hk hp,?_⟩
    apply f.injective
    rw [pow_mul,map_pow,map_one]
    change switch Q (W^k) ^ n = 1
    rwa [he]
  have hd : ContainsAxis H := closed_axis (hc.preimage (switch_continuous (star Q))) hz nn
    (he ▸ (show switch Q (W^k) ∈ H from mem _ (S.pow_mem hw k)))
  have hw' : Diag (f W) := by
    apply central (axis_nonreal hz nn)
    rw [← he]
    change f W * f (W^k) = f (W^k) * f W
    rw [← map_mul,← map_mul,← pow_succ',← pow_succ]
  have ht' : ¬ Diag (f T) := by
    intro h
    exact hm (f.injective (by rw [map_mul,map_mul]; exact h.commutes hw'))
  have hf : (f T)ᴴ * f T = 1 := by
    rw [← Matrix.star_eq_conjTranspose,← map_star,← map_mul,Matrix.star_eq_conjTranspose,hu,map_one]
  have hf' : (f T)ᴴ ∈ H := by
    rw [← Matrix.star_eq_conjTranspose,← map_star,Matrix.star_eq_conjTranspose]
    exact mem _ hi
  have hp := mixed hf (by simpa only [f,switch_trace] using htr) ht'
  have hall := hd.universal hf (mem _ ht) hf' hp
  intro A ha
  have hmem := hall _ (switch_special Q ha)
  change switch (star Q) (switch Q A) ∈ S at hmem
  rwa [restore] at hmem

end QGCT.Control
