module

public import QGCT.Quantum.ResidualDead

/-!
# Two-reader constraints without global normalization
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

lemma Rules.two (a : D.Rules P X Y) (hg : g ∈ D.mass) (h₁ : g ∈ D.readers p)
    (h₂ : g ∈ D.readers w) (ne : w ≠ p) : ∃ b, D.Pair g b p w := by
  have hw := (mem_filter.mp h₂).2
  rcases a.branch hg h₁ with e | ⟨r,q,e⟩
  · rw [e] at hw
    exact (ne (mem_singleton.mp hw)).elim
  rw [e.deps] at hw
  rw [mem_singleton.mp ((mem_insert.mp hw).resolve_left ne)]
  exact ⟨r,e⟩

lemma negation (a : D.Rules P X Y) (h : D.form g = .pass (.lit p false))
    (hl : g ∈ D.live) (T : Finset (Fin n)) (b : Bool) :
    D.Holds P T b 1 (fun x => sig C g x = !traceAt C x p) := by
  apply (a.equation hl T b).map
  intro x hx
  rw [hx,h]
  rfl

lemma Rules.separate (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (hg : g ∈ D.readers (.input i)) (hr : h ∈ D.readers (.input i)) :
    h ∉ D.exits g := by
  intro ht
  have h₁ := (safe_reader hi hg).clear
  have h₂ := (safe_reader hi hr).clear
  obtain ⟨r,hp⟩ := a.two h₂.mass hr ht (by simp)
  apply a.no_alias (b:=false) h₂
  rcases a.branch h₁.mass hg with e | ⟨s,w,e⟩
  · have he : D.FixedAt P ∅ false 2 (.gate h) r := by
      apply ((negation a e (D.mass_live h₁.mass) ∅ false).join (hp.value a ∅ false)).map
      intro x hx
      exact hx.2.trans (by
        change operation r _ (sig C g x) = _
        rw [hx.1]
        cases r <;> simp [operation])
    exact Saved.fixed he (by decide)
  by_cases he : s = r
  · subst s
    refine Saved.copy ht (((e.value a ∅ false).join (hp.value a ∅ false)).map ?_) (by decide)
    intro x hx
    change sig C h x = sig C g x
    obtain ⟨h₃,h₄⟩ := hx
    change sig C h x = operation r _ (sig C g x) at h₄
    rw [h₄,h₃]
    cases r <;> simp [operation]
  refine Saved.copy hr (((e.value a ∅ false).join (hp.value a ∅ false)).map ?_) (by decide)
  intro x hx
  obtain ⟨hu,hv⟩ := hx
  change sig C h x = operation r _ (sig C g x) at hv
  rw [hv,hu]
  cases r <;> cases s <;> cases t : traceAt C x (.input i) <;> simp_all [operation]

structure Twins (D : Frame C A π) (i : Fin n) (g h : Fin C.size) : Prop where
  first : g ∈ D.readers (.input i)
  second : h ∈ D.readers (.input i)
  ne : g ≠ h

lemma Twins.swap (h : D.Twins i g q) : D.Twins i q g := ⟨h.second,h.first,h.ne.symm⟩

lemma Rules.receipt (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hu : u ∈ D.exits g)
    (hf : D.FixedAt P {i} b 1 (.gate g) c) : D.paid P Y {i} b = {g,q,u} := by
  have hg := safe_reader hi ht.first
  exact at_three (a.three hi b) (a.direct hg.clear ht.first (mem_singleton_self i) b)
    (a.direct (safe_reader hi ht.second).clear ht.second (mem_singleton_self i) b)
    (a.earn (hg.step hu).clear hu hf (by decide)) ht.ne (exit_lt hu).ne
    (ne_of_mem_of_not_mem hu (a.separate hi ht.first ht.second)).symm

lemma Rules.twins (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) : D.readers (.input i) = {g,q} := by
  have hg := (safe_reader hi ht.first).clear
  obtain ⟨u,hu⟩ := a.exit hg
  obtain ⟨b,_,hf⟩ := a.force hg.mass ht.first
  apply Subset.antisymm _ (insert_subset ht.first (singleton_subset_iff.mpr ht.second))
  intro r hr
  have hh := a.direct (safe_reader hi hr).clear hr (mem_singleton_self i) b
  rw [a.receipt hi ht hu (hf _ (mem_singleton_self i))] at hh
  simp only [mem_insert,mem_singleton] at hh ⊢
  have hne := ne_of_mem_of_not_mem hu (a.separate hi ht.first hr)
  grind

lemma Rules.only_exit (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) (hu : u ∈ D.exits g) :
    D.exits g = {u} := by
  have hg := safe_reader hi ht.first
  obtain ⟨b,c,hf⟩ := a.force hg.clear.mass ht.first
  apply Subset.antisymm _ (singleton_subset_iff.mpr hu)
  intro r hr
  have hh := a.earn (hg.step hr).clear hr (hf _ (mem_singleton_self i)) (by decide)
  rw [a.receipt hi ht hu (hf _ (mem_singleton_self i))] at hh
  have hn := ne_of_mem_of_not_mem hr (a.separate hi ht.first ht.second)
  exact (mem_insert.mp ((mem_insert.mp hh).resolve_left (exit_lt hr).ne')).resolve_left hn

lemma Rules.private_source (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g q) : D.exits h ≠ {g} := by
  intro hh
  have hg := safe_reader hi ht.first
  obtain ⟨u,hu⟩ := a.exit hg.clear
  obtain ⟨b,c,hf⟩ := a.force hg.clear.mass ht.first
  have hf' := hf _ (mem_singleton_self i)
  have he : g ∈ D.exits h := by simp [hh]
  have hn := exit_lt he
  have hn' := exit_lt hu
  have hq : h ≠ q := by rintro rfl; exact a.separate hi ht.second ht.first he
  have hqu := ne_of_mem_of_not_mem hu (a.separate hi ht.first ht.second)
  apply a.no_private hi hg hh hf' (Z:={g,q,u}) _ (mem_insert_self _ _)
  · exact (a.receipt hi ht hu hf').symm.le
  · simp [ht.ne,hn'.ne,hqu.symm]
  simp [hn.ne,hq,(hn.trans hn').ne]

end Frame

end QGCT.Quantum.Residual
