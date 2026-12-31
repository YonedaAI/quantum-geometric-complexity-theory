module

public import QGCT.Marked.Height

/-!
# A valuation with a common finite scale

Every nonintegral complex number x grows in a valuation in which any
given finite list of constants is bounded by a fixed power of x.
The valuation is chosen once, independently of the observation horizon,
the return time, and the spectrum of the device.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


theorem scale {x : ℂ} (hx : ¬ IsIntegral ℤ x) {I : Type*} [Fintype I] (y : I → ℂ) :
    ∃ (V : ValuationSubring ℂ) (C : ℕ),
      1 < V.valuation x ∧ ∀ i, V.valuation (y i) ≤ V.valuation x ^ C := by
  obtain ⟨W,hw⟩ := outside hx
  have hx0 : x ≠ 0 := fun hh => hx (hh ▸ isIntegral_zero)
  let z := fun i => if y i ∈ W then y i else (y i)⁻¹
  let s := insert x⁻¹ (Set.range z)
  have hs : s ⊆ W.toSubring := by
    rintro a (rfl | ⟨i,rfl⟩)
    · exact W.mem_of_valuation_le_one _ (by
        rw [map_inv₀]
        exact ((inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw).le)
    · unfold z
      split
      · assumption
      · exact (W.mem_or_inv_mem _).resolve_left (by assumption)
  let A := Algebra.adjoin ℤ s
  let R := A.toSubring
  have hr : R ≤ W.toSubring := by
    intro a ha
    exact Algebra.adjoin_induction (p := fun b _ => b ∈ W.toSubring)
      (fun _ hb => hs hb) (fun j => by simp)
      (fun _ _ _ _ hb hd => W.toSubring.add_mem hb hd)
      (fun _ _ _ _ hb hd => W.toSubring.mul_mem hb hd) ha
  have : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range z).insert _)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ A
  let t : R := ⟨x⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have ht : t ≠ 0 := fun ht' => inv_ne_zero hx0 (congrArg Subtype.val ht')
  have hu : ¬ IsUnit t := by
    intro he
    have hh := (W.valuation_eq_one_iff _).mp (he.map (Subring.inclusion hr))
    change W.valuation x⁻¹ = 1 at hh
    rw [map_inv₀,inv_eq_one] at hh
    exact hw.ne' hh
  obtain ⟨V,hv,htv,hd⟩ := cofinal t ht hu
  change V.valuation x⁻¹ < 1 at htv
  rw [map_inv₀] at htv
  have hxV := pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hx0)
  have hg := (inv_lt_one₀ hxV).mp htv
  have h (i : I) : ∃ d : ℕ, V.valuation (y i) ≤ V.valuation x ^ d := by
    have hi : z i ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self _))
    by_cases hiw : y i ∈ W
    · simp only [z,ite_eq_left hiw] at hi
      exact ⟨0,by rw [pow_zero]; exact (V.valuation_le_one_iff _).mpr (hv hi)⟩
    · simp only [z,ite_eq_right hiw] at hi
      have hy : y i ≠ 0 := fun e => hiw (e ▸ W.zero_mem)
      obtain ⟨d,hdl⟩ := hd ⟨_,hi⟩ (fun e => inv_ne_zero hy (congrArg Subtype.val e))
      change V.valuation x⁻¹ ^ d ≤ V.valuation (y i)⁻¹ at hdl
      rw [map_inv₀,map_inv₀,inv_pow] at hdl
      exact ⟨d,(inv_le_inv₀ (pow_pos hxV _) (pos_iff_ne_zero.mpr
        (V.valuation.ne_zero_iff.mpr hy))).mp hdl⟩
  choose c hC using h
  exact ⟨V,univ.sup c,hg,fun i => (hC i).trans
    (pow_le_pow_right₀ hg.le (le_sup (mem_univ i)))⟩

end QGCT.Marked
