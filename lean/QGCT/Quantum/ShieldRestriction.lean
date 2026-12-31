module

public import QGCT.Quantum.ShieldPanels

/-!
# The three-charge inequality after a dense restriction

The threshold counts vertices touched by fixed coordinates. The
number of fixed coordinates may itself be quadratic in m. Every
remaining off-diagonal bit is charged, including the bits incident
to a previously touched vertex.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Switch QGCT.Quantum.Scope

namespace QGCT.Quantum.Shield

variable {m k : ℕ} {E T : Finset (Fin (m*m))} {z : BitString (m*m)}

def problem (T : Finset (Fin (m*m))) (z : BitString (m*m)) : BooleanFunction (m*m) :=
  fun x => directedHamiltonian m (mix T z x)

def free (T : Finset (Fin (m*m))) := arcInputs m \ T

lemma vertices_union (S T : Finset (Fin (m*m))) : vertices (S ∪ T) = vertices S ∪ vertices T := by
  simp only [vertices,image_union]
  ac_rfl

theorem restricted (T : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : 2*(vertices T).card+12*k+30 ≤ m) : Panels (problem T z) (free T) k := by
  refine ⟨sdiff_subset,?_⟩
  intro i hi j hj l hl hij ho R hir hjr hlr hc x
  obtain ⟨hi,hit⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hjt⟩ := mem_sdiff.mp hj
  obtain ⟨hl,hlt⟩ := mem_sdiff.mp hl
  have hm' : 2*((vertices (T ∪ R)).card+15) ≤ m := by
    rw [vertices_union]
    have := vertices_card R
    have := card_union_le (vertices T) (vertices R)
    omega
  obtain ⟨w,hw,he⟩ := test hi hj hl hij ho (T ∪ R) (mix T z x) hm'
  let base (t) := if t ∈ R then x t else w t
  refine ⟨base,fun _ h => ite_eq_left h,?_⟩
  intro a b c
  have heq : mix T z (table i j l base a b c) = table i j l w a b c := by
    funext t
    by_cases ht : t ∈ T
    · have ht' := hw t (mem_union_left _ ht)
      simp [mix,table,ht,ne_of_mem_of_not_mem ht hit,ne_of_mem_of_not_mem ht hjt,
        ne_of_mem_of_not_mem ht hlt,ht']
    have ht' : base t = w t := by
      by_cases hr : t ∈ R
      · simpa [base,mix,hr,ht] using (hw t (mem_union_right _ hr)).symm
      exact ite_eq_right hr
    simp [mix,table,ht,ht']
  rw [problem,heq,he]

theorem free_card (T : Finset (Fin (m*m))) :
    m*(m-1) ≤ (free T).card+(vertices T).card*(vertices T).card := by
  have ht : T.card ≤ (vertices T).card*(vertices T).card :=
    (card_le_card (vertices_internal T)).trans
      (card_image_le.trans_eq (card_product _ _))
  have hf : arcInputs m ⊆ free T ∪ T := by
    intro i hi
    by_cases h : i ∈ T
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  simpa only [card_arcInputs] using (card_le_card hf).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

lemma free_large (T : Finset (Fin (m*m))) (hm : 2*(vertices T).card+12*k+30 ≤ m) :
    k+8*m+1 < (free T).card := by
  have h₁ := free_card T
  have h₂ := Nat.mul_le_mul (show (vertices T).card ≤ m by omega)
    (show 2*(vertices T).card ≤ m by omega)
  have h₃ : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₄ := Nat.mul_le_mul_left m (show 30 ≤ m by omega)
  linarith only [hm,h₁,h₂,h₃,h₄]

theorem gates {C : Circuit signature (m*m) 1} (hk : 0 < k)
    (hm : 2*(vertices T).card+12*cost k+30 ≤ m)
    (hc : C.Computes interpretation (single (problem T z))) :
    3*k*(free T).card ≤ (k+257)*C.size + 195*(free T).card + 27*k + k*loss k m :=
  Panels.gates hk (restricted T z hm) (free_large T hm) hc

theorem complexity_bound (hk : 0 < k)
    (hm : 2*(vertices T).card+12*cost k+30 ≤ m) (z : BitString (m*m)) :
    3*k*(free T).card ≤ (k+257)*complexity interpretation (single (problem T z)) +
      195*(free T).card + 27*k + k*loss k m := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (problem T z))
  rw [← hs]
  exact gates hk hm hc

end QGCT.Quantum.Shield
