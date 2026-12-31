module

public import QGCT.Masking.QueryInterpolationProject
public import Cslib.Computability.Circuit.Boolean.Lupanov

/-!
# Cost of reducing a partial truth table

A projection, two unrestricted tables on the shorter words and
one recursive correction interpolate the prescribed values.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments QGCT.Voting

namespace Coherent.Interpolation

variable {n k : ℕ} {S : Finset (BitString n)}

theorem project_size (h : BitString n → BitString k) (f : BooleanFunction k) :
    size (f ∘ h) ≤ poolCost (coordinates h) + size f := by
  obtain ⟨p,hp⟩ := poolCost_spec (coordinates h)
  have hw (i : Fin k) : ∃ w, ∀ x, p.trace interpretation x w = h x i :=
    mem_available.mp (hp (show (fun x => h x i) ∈ coordinates h from ⟨i,rfl⟩))
  choose w hw using hw
  have hc : complexity interpretation h ≤ poolCost (coordinates h) :=
    complexity_le_of_computes ⟨p,w⟩ (fun x => funext fun i => hw i x)
  exact (complexity_comp_le (I := interpretation) h (single f)).trans
    (Nat.add_le_add_right hc _)

theorem project_linear (W : Fin k → BitString n) :
    poolCost (coordinates (project W)) ≤ k * (6*(n+1)) := by
  apply (range_cost _).trans
  change (∑ i, size (Amplifier.character (W i))) ≤ _
  simpa using sum_le_sum (s := univ)
    (fun i _ => show size (Amplifier.character (W i)) ≤ 6*(n+1)
      from Amplifier.character_small le_rfl _)

theorem select_size (b g r : BooleanFunction n) :
    size (fun x => if b x then r x else g x) ≤ 2*size b + size g + size r + 4 := by
  have hc (f : BooleanFunction n) : Synthesis interpretation (inputs n) {f} (size f) := by
    rw [size,← optimalPrice_singleton]
    exact pool_synthesis _ _
  have he : (fun x => if b x then r x else g x) =
      fun x => (b x && r x) || (!b x && g x) := by
    funext x
    cases b x <;> simp
  rw [he]
  exact (((hc b).and (hc r)).or ((hc b).not.and (hc g))).complexity_le.trans
    (le_of_eq (by ring))

theorem lupanov : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ f : BooleanFunction k,
    k * size f ≤ 2 * 2^k := by
  obtain ⟨m,hm⟩ := Lupanov.complexity_le 1 (by norm_num)
  refine ⟨m+1,fun k hk f => ?_⟩
  have hh := (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k) : 0 < (k:ℝ))).mp (hm k (by omega) f)
  rw [mul_comm,size]
  norm_num at hh
  exact_mod_cast hh

theorem dense : ∃ A : ℕ, ∀ k, ∀ f : BooleanFunction k, k * size f ≤ A * 2^k := by
  classical
  obtain ⟨m,hm⟩ := lupanov
  let B j := univ.sup (fun f : BooleanFunction j => j * size f)
  refine ⟨max 2 ((range m).sup B),?_⟩
  intro j f
  rcases le_or_gt m j with h|h
  · exact (hm j h f).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  have hh : j * size f ≤ B j := le_sup (f := fun g => j * size g) (mem_univ f)
  exact (hh.trans (le_sup (f := B) (mem_range.mpr h))).trans
    ((le_max_right ..).trans (Nat.le_mul_of_pos_right _ (by positivity)))

end Coherent.Interpolation

end QGCT.Masking
