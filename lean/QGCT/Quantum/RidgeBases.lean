module

public import QGCT.Quantum.RidgeLayout

/-!
# The three shapes with two first merges
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {j : Fin n} {g h q u v : Fin C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {d e : ℕ} {U V : Finset (Fin C.size)} {r s t l : Fin C.size}

open scoped Classical

/-- Two first merges q and u, one arm s and one binary merger v. -/
structure Bases (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) (q u s v : Fin C.size) (b c : Bool) : Prop
    extends D.Five k P X Y U V where
  cover : V = {q,u,s,v}
  qu : q ≠ u
  qs : q ≠ s
  qv : q ≠ v
  us : u ≠ s
  uv : u ≠ v
  sv : s ≠ v
  left : D.Root k P X Y U q b
  right : D.Root k P X Y U u c
  one : (D.contacts V s).card = 1
  two_inputs : (D.contacts V v).card = 2

lemma Five.bases (a : D.Five k P X Y U V) :
    (∃ q ∈ V, ∃ b, D.Root k P X Y U q b ∧
      ∀ g ∈ V, g ≠ q → ∃ r ∈ V, ∃ c, D.Arm k X Y U r g c) ∨
    ∃ q u s v b c, D.Bases k P X Y U V q u s v b c := by
  rcases a.layout with ⟨q,hq,hc,ha⟩|⟨q,u,s,v,hV,h₁,h₂,h₃,h₄,h₅,h₆,hq,hu,hs,hv⟩
  · obtain ⟨b,hb⟩ := a.root hq hc
    exact Or.inl ⟨_,hq,b,hb,fun g hg hn => a.arm hg (ha _ hg hn)⟩
  obtain ⟨b,hb⟩ := a.root (by simp [hV]) hq
  obtain ⟨c,hc⟩ := a.root (by simp [hV]) hu
  exact Or.inr ⟨_,_,_,_,_,_,a,hV,h₁,h₂,h₃,h₄,h₅,h₆,hb,hc,hs,hv⟩

variable {d' j' : Bool}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b c)

include a

lemma swap : D.Bases k P X Y U V u q s v c b :=
  ⟨a.toFive,by rw [a.cover,insert_comm],a.qu.symm,a.us,a.uv,a.qs,a.qv,a.sv,
    a.right,a.left,a.one,a.two_inputs⟩

lemma hq : q ∈ V := by simp [a.cover]
lemma hu : u ∈ V := by simp [a.cover]
lemma hs : s ∈ V := by simp [a.cover]
lemma hv : v ∈ V := by simp [a.cover]

lemma pivot :
    (∃ d, D.Arm k X Y U v s d) ∨ (∃ d, D.Arm k X Y U q s d) ∨ (∃ d, D.Arm k X Y U u s d) := by
  obtain ⟨r,hr,d,h⟩ := a.arm a.hs a.one
  have ne := (exit_lt h.after).ne
  simp only [a.cover,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inl ⟨_,h⟩)
  · exact Or.inr (Or.inr ⟨_,h⟩)
  · contradiction
  exact Or.inl ⟨_,h⟩

lemma after_merge (h : D.Arm k X Y U v s d') :
    ∃ j, D.Pair v j (.gate q) (.gate u) := by
  obtain ⟨g,hg,l,hl,ne,j,hj⟩ := a.merge a.hv a.two_inputs
  have hs := exit_lt h.after
  have hg' := exit_lt hj.left
  have hl' := exit_lt hj.right
  have hc (r) (hr : r ∈ V) (ht : r < v) : r = q ∨ r = u := by
    simp only [a.cover,mem_insert,mem_singleton] at hr
    exact hr.imp_right fun h => h.resolve_right (by omega)
  rcases hc _ hg hg' with rfl|rfl <;> rcases hc _ hl hl' with rfl|rfl
  · contradiction
  · exact ⟨_,hj⟩
  · exact ⟨_,hj.swap⟩
  contradiction

lemma before_merge (h : D.Arm k X Y U q s d') :
    ∃ j, D.Pair v j (.gate u) (.gate q) ∨ D.Pair v j (.gate u) (.gate s) := by
  obtain ⟨r,hr,he⟩ := a.right.beyond a.toBasin
  have hr' : r = v := by
    simp only [a.cover,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact (a.left.clean a.toBasin a.hu he).elim
    · exact (exit_lt he).false.elim
    · exact (h.no_extra a.toBasin a.hu a.qu.symm he).elim
    rfl
  subst r
  obtain ⟨t,ht⟩ := exists_mem_ne (show 1 < (D.contacts V v).card by rw [a.two_inputs];decide) u
  obtain ⟨ht,ne⟩ := ht
  have ht' : v ∈ D.exits t :=
    mem_filter.mpr ⟨(mem_sdiff.mp (a.middle a.hv)).1,(mem_filter.mp ht).2⟩
  obtain ⟨j,hj⟩ := a.two (a.clear a.hv).mass he ht' (fun e => ne (Wire.gate.inj e))
  have hne := (exit_lt ht').ne
  have htv := (mem_filter.mp ht).1
  simp only [a.cover,mem_insert,mem_singleton] at htv
  exact ⟨_,htv.elim (fun e => Or.inl (e ▸ hj))
    (fun hh => Or.inr (((hh.resolve_left ne).resolve_right hne) ▸ hj))⟩

end Bases

end QGCT.Quantum.Residual.Frame
