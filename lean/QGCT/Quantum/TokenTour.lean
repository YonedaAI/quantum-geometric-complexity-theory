module

public import QGCT.Quantum.TokenCell

/-!
# Realizing a common pair by a spanning tour

Order the cells cyclically. Insert the token before the chosen cell
and the entire port cycle inside that cell, immediately after d.
Reverse the labels of the chosen cell. The resulting tour uses the
two specified table entries and no other variable edges.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace QGCT.Quantum.Token
open Node

variable {I P : Type} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]
    {σ : Perm P} {τ : Perm I} {X Y : I → P → Bool}

theorem transfer {V W : Type*} [Fintype V] (g : V ≃ W) {π : Perm V}
    (hπ : π.IsCycleOn Set.univ) : (g.permCongr π).IsCycleOn Set.univ := by
  refine ⟨(g.permCongr π).bijective.bijOn_univ,fun x _ y _ => ?_⟩
  obtain ⟨a,rfl⟩ := g.surjective x
  obtain ⟨b,rfl⟩ := g.surjective y
  apply CompleteCrossing.propagate
    (P := fun v => (g.permCongr π).SameCycle (g a) (g v)) _
    Perm.SameCycle.rfl (hπ.2 (Set.mem_univ a) (Set.mem_univ b))
  intro i hi
  simpa using hi.apply_right

def step (τ : Perm I) (σ : Perm P) (i : I) (p : P) : Node I P → Node I P
  | token => b i
  | b j => c j
  | c j => d j
  | d j => if j = i then port (σ p) else e j
  | e j => f j
  | f j => if τ j = i then token else b (τ j)
  | port q => if q = p then e i else port (σ q)

omit [Fintype I] [Fintype P] in
lemma step_onto (τ : Perm I) (σ : Perm P) (i : I) (p : P) :
    Function.Surjective (step τ σ i p) := by
  intro v
  cases v with
  | token => exact ⟨f (τ.symm i),by simp [step]⟩
  | b j =>
    by_cases h : j = i
    · exact ⟨token,by simp [step,h]⟩
    exact ⟨f (τ.symm j),by simp [step,h]⟩
  | c j => exact ⟨b j,rfl⟩
  | d j => exact ⟨c j,rfl⟩
  | e j =>
    by_cases h : j = i
    · exact ⟨port p,by simp [step,h]⟩
    exact ⟨d j,by simp [step,h]⟩
  | f j => exact ⟨e j,rfl⟩
  | port q =>
    by_cases h : σ.symm q = p
    · exact ⟨d i,by simp [step,← h]⟩
    exact ⟨port (σ.symm q),by simp [step,h]⟩

def route (τ : Perm I) (σ : Perm P) (i : I) (p : P) : Perm (Node I P) :=
  Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (step_onto τ σ i p))

lemma route_apply (τ : Perm I) (σ : Perm P) (i : I) (p : P) (v : Node I P) :
    route τ σ i p v = step τ σ i p v := rfl

theorem route_cycle (hτ : τ.IsCycleOn Set.univ) (hσ : σ.IsCycleOn Set.univ)
    (i : I) (p : P) : (route τ σ i p).IsCycleOn Set.univ := by
  let ρ := route τ σ i p
  let S := ρ.SameCycle token
  have next {v} (h : S v) : S (step τ σ i p v) := Perm.SameCycle.apply_right h
  have hb : S (b i) := next (v := token) Perm.SameCycle.rfl
  have hd : S (d i) := next (v := c i) (next (v := b i) hb)
  have hp : S (port (σ p)) := by simpa [step] using next hd
  have ports (q) : S (port q) := by
    apply CompleteCrossing.propagate (P := fun q => S (port q)) _ hp
      (hσ.2 (Set.mem_univ _) (Set.mem_univ q))
    intro r hr
    by_cases h : r = p
    · exact h ▸ hp
    simpa [step,h] using next hr
  have he (j) (h : S (b j)) : S (e j) := by
    by_cases hj : j = i
    · subst j
      simpa [step] using next (ports p)
    simpa [step,hj] using next (next (v := c j) (next (v := b j) h))
  have all (j) : S (b j) := by
    apply CompleteCrossing.propagate (P := fun j => S (b j)) _ hb
      (hτ.2 (Set.mem_univ _) (Set.mem_univ j))
    intro r hr
    by_cases h : τ r = i
    · rw [h]; exact hb
    simpa [step,h] using next (next (v := e r) (he r hr))
  have hall (v) : S v := by
    cases v with
    | token => exact Perm.SameCycle.rfl
    | b j => exact all j
    | c j => exact next (v := b j) (all j)
    | d j => exact next (v := c j) (next (v := b j) (all j))
    | e j => exact he j (all j)
    | f j => exact next (v := e j) (he j (all j))
    | port q => exact ports q
  exact ⟨ρ.bijective.bijOn_univ,fun x _ y _ => (hall x).symm.trans (hall y)⟩

def flipCell (i : I) : Node I P → Node I P
  | b j => if j = i then f j else b j
  | c j => if j = i then e j else c j
  | e j => if j = i then c j else e j
  | f j => if j = i then b j else f j
  | v => v

def flip (i : I) : Perm (Node I P) :=
  let hf : Function.Involutive (flipCell (P := P) i) := by
    intro v
    cases v with
    | b j | c j | e j | f j => by_cases h : j = i <;> simp [flipCell,h]
    | _ => rfl
  ⟨flipCell i,flipCell i,hf,hf⟩

omit [Fintype I] [Fintype P] in
lemma flip_arc (τ : Perm I) {i : I} {p : P} (hx : X i p = true) (hy : Y i p = true)
    (v : Node I P) : Arc σ X Y (flipCell i v) (flipCell i (step τ σ i p v)) := by
  cases v with
  | token => simpa [step,flipCell] using (Arc.tf (σ := σ) (X := X) (Y := Y) i)
  | b j =>
    by_cases hj : j = i
    · subst j; simp [step,flipCell]; exact .fe _
    simp [step,flipCell,hj]; exact .bc _
  | c j =>
    by_cases hj : j = i
    · subst j; simp [step,flipCell]; exact .ed _
    simp [step,flipCell,hj]; exact .cd _
  | d j =>
    by_cases hj : j = i
    · subst j; simp [step,flipCell]; exact .outgoing _ _ hy
    simp [step,flipCell,hj]; exact .de _
  | e j =>
    by_cases hj : j = i
    · subst j; simp [step,flipCell]; exact .cb _
    simp [step,flipCell,hj]; exact .ef _
  | f j =>
    by_cases hj : j = i
    · subst j
      by_cases ht : τ i = i
      · simp [step,flipCell,ht]; exact .bt _
      · simp [step,flipCell,ht]; exact .bb _ _
    by_cases ht : τ j = i
    · simp [step,flipCell,hj,ht]; exact .ft _
    · simp [step,flipCell,hj,ht]; exact .fb _ _
  | port q =>
    by_cases h : q = p
    · subst q; simp [step,flipCell]; exact .incoming _ _ hx
    simp [step,flipCell,h]; exact .link _

theorem of_common_pair (hσ : σ.IsCycleOn Set.univ) {i : I} {p : P}
    (hx : X i p = true) (hy : Y i p = true) : Tour σ X Y := by
  obtain ⟨τ,hτ,_⟩ := (univ : Finset I).exists_cycleOn
  rw [coe_univ] at hτ
  let g : Perm (Node I P) := flip i
  refine ⟨_,transfer g (route_cycle hτ hσ i p),fun w => ?_⟩
  obtain ⟨v,rfl⟩ := g.surjective w
  rw [permCongr_apply,symm_apply_apply]
  exact flip_arc τ hx hy v

theorem tour_iff (hσ : σ.IsCycleOn Set.univ) :
    Tour σ X Y ↔ ∃ i p, X i p = true ∧ Y i p = true := by
  refine ⟨common_pair,?_⟩
  rintro ⟨i,p,hx,hy⟩
  exact of_common_pair hσ hx hy

end QGCT.Quantum.Token
