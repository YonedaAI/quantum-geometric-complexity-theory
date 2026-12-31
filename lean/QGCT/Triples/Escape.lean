module

public import QGCT.Triples.Cost
public import QGCT.Triples.Lengths

/-!
# Arbitrarily long exact-three errors for every efficient reading
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Triples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Consistency.Width
open QGCT.Cycles.CloudGeometry (Edge)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

/-- The fixed calibration makes the empty conjunction harmless before
invoking the uniform separation statement. -/
theorem escape (hg : YonedaAI.UniformGoal) {g : Formula → Bool}
    (hp : ComputableInPolyTime g encCNF encBool) (L : ℕ) :
    ∃ φ : Formula, L ≤ size φ ∧ φ.IsExactThreeDistinct ∧
      ¬(g φ = true ↔ φ.Satisfiable) := by
  let F : Set Word := {x | g (formula x) = true}
  have hf : F ∈ P encBits := by
    exact ⟨_,hp.comp cnfDecoder.computableInPolyTime,fun _ => Iff.rfl⟩
  obtain ⟨ψ,hψ,he⟩ := Width.lower hg (hybrid_poly hf) L
  have hn : ¬ Binary (encCNF (raised L ψ)) :=
    fun h => he (hybrid_calibrated F _ h)
  have hr := raised_regular L hψ
  have hx : (raised L ψ).IsExactThreeDistinct :=
    fun C hc => ⟨(hr C hc).1,(hr C hc).2.1⟩
  have hl : L ≤ size (raised L ψ) := by
    rw [Binary,decode] at hn
    push Not at hn
    obtain ⟨C,hc,_⟩ := hn
    obtain ⟨a,b,c,rfl⟩ := three (hr C hc).1
    have hb := name_bound hc (show a ∈ [a,b,c] from List.mem_cons_self)
    rw [(hr _ hc).2.2 a List.mem_cons_self] at hb
    unfold magnify at hb
    unfold size
    omega
  refine ⟨_,hl,hx,?_⟩
  rw [Right,hybrid_outside hn,semantics,decode] at he
  unfold F at he
  simp only [Set.mem_ofPred_eq,decode] at he
  exact he
end QGCT.Triples
