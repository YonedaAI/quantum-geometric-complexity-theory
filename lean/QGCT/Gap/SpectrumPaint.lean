module

public import QGCT.Gap.SpectrumAdd

/-!
# Extending any solution to integral color weights

In cyclic order the regular edges carry t and b−t.
The three-color edge at an equation carries b−z, x and y.
The remaining edge carries y and b−y in reverse order.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

open Separate.Lists

namespace Network

variable [Fintype V] [Fintype E] {A : System V E}

open Separate.Lists.Dyadic (tone)

def paint (A : System V E) (b : ℕ) (t : V → ℕ) (d : Edge V E) (c : Color) :=
  match d with
  | .inl (i,j) =>
    let x := t (source A i)
    if j = 0 ∨ j = 5 then tone 0 x (b-x) c
    else if j = 1 ∨ j = 3 then tone x (b-x) 0 c
    else tone (b-x) 0 x c
  | .inr (e,j) =>
    if j = 0 then tone (b-t (A.z e)) (t (A.x e)) (t (A.y e)) c
    else tone (t (A.y e)) 0 (b-t (A.y e)) c

variable {t : V → ℕ} (h : A.Represents b t)

include h

theorem support : (graph A).Supported (paint A b t) := by
  rintro (⟨i,j⟩|⟨e,j⟩) c
  · fin_cases j <;> fin_cases c <;> simp [graph,allowed,paint,tone]
    intro he
    rw [he]
    simp [source,h.start]
  fin_cases j <;> fin_cases c <;> simp [graph,allowed,paint,tone]

omit [Fintype V] [Fintype E] in
theorem exact (d : Edge V E) : Separate.Lists.Graph.row (paint A b t) d = b := by
  have h₀ : ∀ i, t (source A i) ≤ b := fun i => h.bounded _
  have hr : Separate.Lists.Graph.row (paint A b t) d =
      paint A b t d 0 + paint A b t d 1 + paint A b t d 2 := by
    simp [Separate.Lists.Graph.row,Color,Fin.sum_univ_succ,Nat.add_assoc]
  rw [hr]
  rcases d with ⟨i,j⟩|⟨e,j⟩
  · have := h₀ i
    fin_cases j <;> simp [paint,tone] <;> omega
  have := h.bounded (A.z e)
  have := h.add e
  fin_cases j <;> simp [paint,tone] <;> omega

theorem node_bound (i : Occ V E) (j : Fin 3) (c : Color) :
    (graph A).port (paint A b t) (node i j) c ≤ b := by
  have hf : source A ((ring A).next.symm i) = source A i := by
    simpa using ((ring A).fixed ((ring A).next.symm i)).symm
  have := h.bounded (source A i)
  fin_cases j <;> fin_cases c <;> simp [at_p,at_q,at_r,paint,tone,hf] <;> omega

theorem gate_bound (e : E) (j : Fin 3) (c : Color) :
    (graph A).port (paint A b t) (gate e j) c ≤ b := by
  have := h.bounded (A.z e)
  have := h.add e
  fin_cases j <;> fin_cases c <;> simp [at_a,at_b,at_flip,paint,tone,source] <;> omega

theorem coloring : (graph A).Coloring b (paint A b t) := by
  refine ⟨support h,exact h,?_⟩
  rintro (⟨i,j⟩|⟨i,j⟩|⟨e,j⟩) c
  · exact node_bound h i j c
  · refine (at_leaf _ _ _ _ _).trans ?_
    refine le_trans ?_ (exact h (near i (index j))).le
    exact single_le_sum (f:=paint A b t (near i (index j))) (fun _ _ => Nat.zero_le _) (mem_univ c)
  exact gate_bound h e j c

omit h in
theorem coloring_iff (A : System V E) (b : ℕ) :
    (∃ u, (graph A).Coloring b u) ↔ A.Accepts b :=
  ⟨fun ⟨_,hu⟩ => Decode.accepts hu,fun ⟨_,ht⟩ => ⟨_,coloring ht⟩⟩

end Network

end QGCT.Gap.Cover.Spectrum
