module

public import QGCT.Quantum.ResidualJoint

/-!
# Before a shared reader could save only six gates, both exits must meet
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

variable {r s t l : Fin C.size}

namespace Joint

variable (J : D.Joint k P X Y i j g r s h u v b)

include J

lemma covers (ht : t ∈ D.paid P Y {i,j} (!b))
    (hn : t ∉ ({g,r,s,h,u} : Finset _)) :
    D.paid P Y {i,j} (!b) = {t,g,r,s,h,u} := by
  have H : {t,g,r,s,h,u} ⊆ D.paid P Y {i,j} (!b) := insert_subset ht J.claimed
  symm
  apply eq_of_subset_of_card_le H
  apply (J.sealed.six J.left J.right (!b)).trans
  rw [card_insert_of_notMem hn]
  simp [J.first.ne,J.second.ne,(exit_lt J.one).ne,J.ug.symm,J.distinct,J.hr.symm,
    (exit_lt J.two).ne,J.swap.hr.symm,J.us.symm,J.hu]

lemma six (ne : u ≠ v) : D.paid P Y {i,j} (!b) = {v,g,r,s,h,u} := by
  have hv := J.swap.usaved
  rw [pair_comm] at hv
  exact J.covers hv (by simp [J.swap.ug,J.swap.us,(exit_lt J.three).ne',J.swap.hu.symm,ne.symm])

omit J in
private lemma pair_both (a : D.Rules P X Y) (hm : t ∈ D.mass)
    (hu : t ∈ D.exits u) (hv : t ∈ D.exits v) (ne : u ≠ v)
    {c : Bool} (h₁ : D.FixedAt P T b d (.gate u) c)
    (h₂ : D.FixedAt P T b e (.gate v) c) :
    D.FixedAt P T b (d+e+1) (.gate t) c := by
  obtain ⟨_,h⟩ := a.two hm hu hv (fun e => ne (Wire.gate.inj e.symm))
  exact h.constant a h₁ h₂

lemma cascade (ne : u ≠ v) (he : u ∈ D.exits h) : False := by
  have eq := J.six ne
  have hf := pair_both J.toRules J.usafe.clear.mass he J.two J.hr J.hfixed J.rfixed
  obtain ⟨l,hl,hn⟩ := J.toRules.further J.right J.second.swap J.usafe.clear
  have hh := J.toRules.earn (J.usafe.step hl).clear hl hf (by decide)
  rw [eq] at hh
  have h₁ := exit_lt hl
  have h₂ := (exit_lt he).trans h₁
  have h₃ := (exit_lt J.one).trans h₂
  have h₄ := (exit_lt J.two).trans h₁
  have eq' : l = v := by
    simpa [hn,h₁.ne',h₂.ne',h₃.ne',h₄.ne'] using hh
  subst l
  have hv := pair_both J.toRules J.swap.usafe.clear.mass hl J.three J.us hf J.sfixed
  obtain ⟨t,ht⟩ := J.toRules.exit J.swap.usafe.clear
  have he' := J.toRules.earn (J.swap.usafe.step ht).clear ht hv (by decide)
  rw [eq] at he'
  have h₅ := exit_lt ht
  simp [h₅.ne',(h₁.trans h₅).ne',(h₂.trans h₅).ne',(h₃.trans h₅).ne',
    (h₄.trans h₅).ne',((exit_lt J.three).trans h₅).ne'] at he'

lemma same : u = v := by
  by_contra ne
  obtain ⟨t,ht,hn,hm⟩ := J.leaves
  have he := J.toRules.earn (J.hsafe.step ht).clear ht J.hfixed (by decide)
  rw [J.six ne] at he
  have hl := exit_lt ht
  have hy : t = v ∨ t = u := by
    simpa [hn,hm,hl.ne',((exit_lt J.one).trans hl).ne'] using he
  rcases hy with rfl|rfl
  · exact J.swap.cascade (Ne.symm ne) ht
  exact J.cascade ne ht

end Joint

end Frame

end QGCT.Quantum.Residual
