module

public import QGCT.Uniform.Ratios
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Binary witness weights and the optimal approximation radius
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Filter

namespace QGCT.Uniform

namespace Ratio

theorem integer {F : Word → ℕ} (h : F ∈ SharpP encBits) :
    IsComputable F encBits encNat := by
  obtain ⟨t,s,_,hc,_⟩ := SharpP.computableInPolySpace h
  exact ⟨t,_,hc⟩

variable (R : Ratio)

theorem cuts : R.reading.EffectiveCuts := by
  intro q
  by_cases h : q < 0
  · have he : {x | (q:ℝ) < R.reading.value x} = (∅ : Set Word)ᶜ :=
      Set.eq_univ_of_forall (fun x => lt_of_lt_of_le (by exact_mod_cast h) (R.reading.lo x))
        |>.trans (Set.compl_empty).symm
    rw [he]
    exact (isDecidable_of_mem_P empty_mem_P).compl
  have he : {x | (q:ℝ) < R.reading.value x} =
      {x | (q:ℝ) * R.bottom x < R.top x} := by
    ext x
    exact lt_div_iff₀ (show (0:ℝ) < R.bottom x by exact_mod_cast R.positive x)
  rw [he,compare_eq _ _ _ (le_of_not_gt h)]
  let c := fun p : ℕ × ℕ => decide (q.num.natAbs * p.2 < q.den * p.1)
  have hc : ComputableInPolyTime c (encProd encNat encNat) encBool := by polytime [c]
  exact isDecidable_iff.mpr ⟨_,hc.isComputable.comp ((integer R.numerator).prod
    (enc := encProd encNat encNat) (integer R.denominator)),fun _ => by simp [c]⟩

theorem radius_zero (h : P encBits = NP encBits) : R.reading.radius = 0 := by
  obtain ⟨U⟩ := exists_universal
  linarith only [R.reading.metric_identity U R.cuts,R.vanishing h U]

theorem quiet (h : P encBits = NP encBits) (S : Quiet) :
    IsCompactOperator (R.reading.commutator S.pair) := by
  obtain ⟨U⟩ := exists_universal
  exact (compact_iff _).mpr (le_antisymm
    ((R.reading.quiet_bound S U R.cuts).trans_eq (R.vanishing h U)) (essential_nonneg _))

section

variable (F : Word → ℕ)

def amplified (hF : F ∈ SharpP encBits) : Ratio where
  top x := 2^x.length * F x
  bottom x := 2^x.length * F x + 1
  numerator := by
    have ht : (fun x : Word => 2^x.length) ∈ SharpP encBits := by
      simpa [encBits] using (SharpP.two_pow_mem (enc := encBits) Polynomial.X)
    exact SharpP.mul_mem ht hF
  denominator := by
    have ht : (fun x : Word => 2^x.length) ∈ SharpP encBits := by
      simpa [encBits] using (SharpP.two_pow_mem (enc := encBits) Polynomial.X)
    exact SharpP.add_one_mem (SharpP.mul_mem ht hF)
  positive _ := Nat.succ_pos _
  bounded _ := Nat.le_succ _

end

end Ratio
end QGCT.Uniform
