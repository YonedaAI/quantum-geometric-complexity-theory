module

public import QGCT.Quantum.SurplusPacking

/-!
# Combining disjoint local savings
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

open QGCT.BooleanSemantics QGCT.Quantum.Elimination QGCT.Quantum.Bridge

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {f : BooleanFunction n}

lemma Pack.assign (h : Pack A) :
    ∃ z : BitString n, ∀ p ∈ A, ∀ i ∈ p.labels, ∀ x, mix (used A) z x i = p.b := by
  classical
  let z : BitString n := fun i => decide (∃ p ∈ A, i ∈ p.labels ∧ p.b = true)
  refine ⟨z,?_⟩
  intro p hp i hi x
  have hu : i ∈ used A := mem_biUnion.mpr ⟨p,hp,hi⟩
  rw [mix,ite_eq_left hu]
  by_cases hb : p.b = true
  · rw [hb];exact decide_eq_true ⟨p,hp,hi,hb⟩
  have hn : ¬ ∃ q ∈ A, i ∈ q.labels ∧ q.b = true := by
    rintro ⟨q,hq,hq',he⟩
    have hne : p ≠ q := fun e => hb (e.symm ▸ he)
    exact disjoint_left.mp (h.labels hp hq hne) hi hq'
  simp [z,hn,Bool.eq_false_iff.mpr hb]

lemma Pack.plan (h : Pack A) :
    ∃ z : BitString n, Plan C (mix (used A) z) (fun _ => True)
      (A.biUnion Gain.dead) (spent A) := by
  obtain ⟨z,hz⟩ := h.assign
  let M := mix (used A) z
  let D := A.biUnion Gain.dead
  have fix {p : Gain C E} (hp : p ∈ A) {w c} (h : Fixed C p.i p.j p.b w c) :
      Constant (valueOn C M w) :=
    ⟨c,fun x => h _ (hz p hp _ (by simp [Gain.labels]) x)
      (hz p hp _ (by simp [Gain.labels]) x)⟩
  refine ⟨z,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ used A
    · exact Or.inl ⟨z i,fun _ => ite_eq_left hi⟩
    exact Or.inr (fun _ => ite_eq_right hi)
  · intro g hg hd
    obtain ⟨p,hp,hg'⟩ := mem_biUnion.mp hd
    exact p.out g hg' hg
  intro g hg
  by_cases hc : Constant (valueOn C M (.gate g))
  · obtain ⟨c,he⟩ := hc
    exact Or.inl (Or.inl ⟨c,fun x _ => he x⟩)
  have live (a) : Live (C:=C) D ((C.program.lines g).wires a) := by
    intro j hj hd
    obtain ⟨p,hp,hj'⟩ := mem_biUnion.mp hd
    obtain ⟨c,he⟩ := p.sealed j hj' g (mem_image.mpr ⟨a,mem_univ _,hj⟩)
    exact hc (fix hp he)
  by_cases ht : g ∈ spent A
  · obtain ⟨p,hp,hg'⟩ := mem_biUnion.mp ht
    obtain ⟨w,hw,c,hc'⟩ := p.saved g hg' (fun h => hg (mem_biUnion.mpr ⟨p,hp,h⟩))
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    rw [valueOn_gate] at hc
    obtain ⟨j,hj⟩ := bypass _ a (fun j => valueOn C M ((C.program.lines g).wires j))
      (fix hp hc') hc
    exact Or.inl (Or.inr ⟨_,legal C g j,live j,fun x _ =>
      congrFun ((valueOn_gate (C:=C) (α:=M) g).trans hj) x⟩)
  exact Or.inr ⟨ht,live⟩

theorem Pack.rebuild (h : Pack A) (hc : C.Computes interpretation (single f)) :
    ∃ (z : BitString n) (G : Circuit signature n 1),
      G.Computes interpretation (single (fun x => f (mix (used A) z x))) ∧
      G.size + 3*(used A).card + A.card ≤ C.size+2 := by
  obtain ⟨z,hz⟩ := h.plan
  obtain ⟨G,g,hg,hs,he⟩ := hz.rebuild
  rw [h.bounds.1,← add_assoc] at hs
  refine ⟨z,G,?_,hs⟩
  intro x
  rw [hg]
  funext i
  exact (he x trivial).symm.trans (congrFun (hc _) 0)

end QGCT.Quantum.Surplus
