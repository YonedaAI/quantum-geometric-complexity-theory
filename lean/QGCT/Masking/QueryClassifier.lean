module

public import QGCT.Masking.QueryTable
public import QGCT.Moments.Circuits

/-!
# Truth-table classifiers for small classes

Any nontrivial property that certifies membership in the class needs
an almost full linear number of binary gates. For bounded-error quantum
recognition the squared query count has a corresponding lower bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)
open scoped Classical

namespace Coherent.Table

variable {n m k : ℕ} (e : BitString n ≃ Fin m) {C : Finset (BooleanFunction n)}

include e in
theorem length_eq : m = 2^n := by
  simpa [BitString] using (Fintype.card_congr e).symm

def classifier (C : Finset (BooleanFunction n)) : BooleanFunction m :=
  fun x => decide ((encode e).symm x ∈ C)

@[simp] theorem classifier_encode (C : Finset (BooleanFunction n)) (g : BooleanFunction n) :
    classifier e C (encode e g) = true ↔ g ∈ C := by
  simp [classifier]

theorem exact_read {R : BooleanFunction m} {D : Finset (Fin m)}
    (hD : DependsOn R (D : Set (Fin m))) :
    ∃ E : Experiment n (#D), ∀ g, E.accept g = if R (encode e g) then 1 else 0 := by
  have : NeZero m := ⟨by rw [length_eq e]; positivity⟩
  exact ⟨experiment e (readAlgorithm R D) _,fun g =>
    (accept ..).trans (readAlgorithm_exact R D hD _)⟩

/-- The support of a nonzero classifier is contained in the specified
class. It need not include the whole class. -/
theorem certifier_size (hc : #C ≤ 2^k) {R : BooleanFunction m}
    (hp : ∀ g, R (encode e g) = true → g ∈ C) (h₀ : ∃ g, R (encode e g) = true) :
    m ≤ k + 1 + size R := by
  obtain ⟨c,hc',hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single R)
  have hd : DependsOn R (c.inputSupport : Set (Fin m)) := by
    intro x y h
    exact congrFun (hc'.dependsOn h) 0
  obtain ⟨E,hE⟩ := exact_read e hd
  obtain ⟨g,hg⟩ := h₀
  have hz (f) (hf : f ∉ C) : E.accept f = 0 := by rw [hE,ite_eq_right (mt (hp f) hf)]
  have he := E.one_sided hc hz (g := g) (by rw [hE,ite_eq_left hg]; norm_num)
  have hl := c.card_inputSupport_le_cost_binaryCost
  have hb := c.program.cost_binaryCost_le
  apply (length_eq e).le.trans
  rw [size,← hs]
  omega

theorem classifier_size (hc : #C ≤ 2^k) (h₀ : C.Nonempty) :
    m ≤ k + 1 + size (classifier e C) := by
  obtain ⟨g,hg⟩ := h₀
  exact certifier_size e hc (fun f => (classifier_encode e C f).mp)
    ⟨g,(classifier_encode e C g).mpr hg⟩

theorem classifier_queries [NeZero m] (hc : #C ≤ 2^k) (h₀ : C.Nonempty) :
    m ≤ k + 12 * minimumBitQueries (classifier e C) ^ 2 := by
  let R := classifier e C
  let t := minimumBitQueries R
  obtain ⟨Z,inst,B,hB⟩ := minimumBitQueries_spec R
  let E := experiment e B t
  have h (g) (hg : g ∈ C) (f) (hf : f ∉ C) : (1:ℝ)/3 ≤ E.accept g - E.accept f := by
    have hl := hB (encode e g)
    have hu := hB (encode e f)
    rw [ite_eq_left ((classifier_encode e C g).mpr hg)] at hl
    rw [ite_eq_right (mt (classifier_encode e C f).mp hf)] at hu
    unfold E t
    rw [accept,accept]
    linarith
  have hh := E.boundary hc h₀ (by norm_num) h
  apply (length_eq e).le.trans
  change 2^n ≤ k + 12*t^2
  exact_mod_cast (show (2:ℝ)^n ≤ k + 12*(t:ℝ)^2 by linarith only [hh])

/-- Upper bound for an arbitrary truth-table classifier. The final
projector and the workspace size are free in this query cost model. -/
theorem universal_read (R : BooleanFunction m) :
    ∃ E : Experiment n m, ∀ g, E.accept g = if R (encode e g) then 1 else 0 := by
  have hd : DependsOn R ((univ : Finset (Fin m)) : Set (Fin m)) := by
    intro x y h
    exact congrArg R (funext fun i => h i (mem_univ _))
  have he := exact_read e hd
  rw [show #(univ : Finset (Fin m)) = m by simp] at he
  exact he

end Coherent.Table

end QGCT.Masking
