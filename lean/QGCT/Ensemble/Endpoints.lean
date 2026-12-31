module

public import QGCT.Ensemble.Closure

/-!
# The zero cell and the exact simultaneous control criterion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}

theorem zero_cell : reach tick (reflect 0) = finitePart := by
  apply le_antisymm small_edge
  intro A hA
  obtain ⟨X,hX,rfl⟩ := Submonoid.mem_map.mp hA
  clear hA
  change X.val ∈ reach tick (reflect 0)
  change X ∈ Subgroup.closure ({U,Torsion.zero} : Set GL₂) at hX
  have aux (Y : GL₂) (h : Y ∈ ({U,Torsion.zero} : Set GL₂)) :
      Y.val ∈ reach tick (reflect 0) ∧ Y ^ 6 = 1 := by
    rcases h with rfl | hy
    · exact ⟨(available _ _).1,U_six⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨(available _ _).2,R_six _⟩
  induction hX using Subgroup.closure_induction_left with
  | one => exact Submonoid.one_mem _
  | mul_left Y hy Z _ ih => exact Submonoid.mul_mem _ (aux Y hy).1 ih
  | inv_mul_cancel Y hy Z _ ih =>
    have he : Y ^ 5 = Y⁻¹ := by rw [← mul_eq_one_iff_eq_inv,← pow_succ,(aux Y hy).2]
    rw [← he,Units.val_mul,Units.val_pow_eq_pow_val]
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ (aux Y hy).1 _) ih

theorem zero_count : Nat.card (reach tick (reflect 0)) = 72 := by
  rw [zero_cell]
  let g : group U Torsion.zero → finitePart :=
    fun A => ⟨A.val.val,Submonoid.mem_map.mpr ⟨A.val,A.property,rfl⟩⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (Units.ext (Subtype.ext_iff.mp h))
  have hs : Function.Surjective g := by
    rintro ⟨A,hA⟩
    obtain ⟨Y,hY,rfl⟩ := Submonoid.mem_map.mp hA
    exact ⟨⟨Y,hY⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hi,hs⟩)]
  exact small.2

def Independent (t : I → ℝ) := ∀ f : I → Spin, (∀ i, Special (f i)) → f ∈ bank t

theorem probe_ne : probe ≠ 1 := by
  intro h
  have he := congrArg (fun A : Spin => A 0 1) h
  norm_num [probe,frame] at he

theorem independent (ht : ∀ i, |t i| < 1) (hp : ∀ i, 0 ≤ t i) :
    Independent t ↔ (∀ i, 0 < t i) ∧ Function.Injective t := by
  constructor
  · intro h
    constructor
    · intro i
      have hh := single (h (fun _ => probe) (fun _ => probe_special)) i
      exact lt_of_le_of_ne (hp i) (fun he => zero_misses (he.symm ▸ hh))
    intro i j he
    by_contra hn
    let g : I → Spin := fun k => if k = i then probe else 1
    have hg : ∀ k, Special (g k) := by
      intro k
      unfold g
      split
      · exact probe_special
      exact identity
    have hh := together (h g hg) he
    exact probe_ne (by simpa [g,Ne.symm hn] using hh)
  rintro ⟨hu,hi⟩ g hg
  exact identity_fiber ht hp hg (fun _ _ he => congrArg g (hi he))
    (fun i he => ((hu i).ne' he).elim)

end QGCT.Ensemble
