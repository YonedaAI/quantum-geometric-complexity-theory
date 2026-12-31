module

public import QGCT.Gap.DirectClean

/-!
# No mixing across favored settings

Independently for each block, a wire either ignores
its favored settings for all rejected backgrounds or
is fixed over the backgrounds at every favored setting.
The proof uses zero loss at a controlling value.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {I : Type} {e : I × Vertex ≃ Fin n}

variable {L : I → Vertex} {j₀ : I} {p q : Row}

def Ignores (e : I × Vertex ≃ Fin n) (L : I → Vertex) (u : I) (x : Wire n) :=
  ∀ p q, Favored (L u) p → Favored (L u) q → ∀ a, readout e a = false →
    x (paint e u p a) = x (paint e u q a)

def Concentrated (e : I × Vertex ≃ Fin n) (L : I → Vertex) (u : I) (x : Wire n) :=
  ∀ p, Favored (L u) p → Fixed e u p x

theorem Ignores.fixed (h : Ignores e L j₀ x) (hp : Favored (L j₀) p)
    (hf : Fixed e j₀ p x) : Concentrated e L j₀ x := by
  intro q hq a ha
  rw [h _ _ hq hp _ ha,hf _ ha,h _ _ hp hq _ (zero_read e)]

theorem Concentrated.attains (h : Concentrated e L j₀ x) (hh : ¬ Ignores e L j₀ x)
    (β : Bool) : ∃ p, Favored (L j₀) p ∧ ∀ a, readout e a = false → x (paint e j₀ p a) = β := by
  unfold Ignores at hh
  push Not at hh
  obtain ⟨p,q,hp,hq,a,ha,hn⟩ := hh
  by_cases he : x (paint e j₀ p a) = β
  · exact ⟨p,hp,fun b hb => (h _ hp _ hb).trans ((h _ hp _ ha).symm.trans he)⟩
  exact ⟨q,hq,fun b hb =>
    (h _ hq _ hb).trans ((h _ hq _ ha).symm.trans (other_value hn he))⟩

theorem fixed_control (hc : SlicesClean e P L) (hz : z ∈ P.gates)
    (hx : x ∈ P.args z) (hh : ¬ Ignores e L j₀ x) (hf : Concentrated e L j₀ x)
    (hy : y ∈ P.args z) (hi : Ignores e L j₀ y) : Concentrated e L j₀ y := by
  obtain ⟨β,hβ⟩ := stops hz hx
  obtain ⟨p,hp,h⟩ := hf.attains hh β
  have hg : Fixed e j₀ p z := fun a ha => hβ _ _ (h a ha) (h _ (zero_read e))
  exact hi.fixed hp (hc _ _ hp _ hz _ hx _ hy hg (hf _ hp))

theorem local_dichotomy (hc : SlicesClean e P L) (u : I) (hw : x ∈ P.all) :
    Ignores e L u x ∨ Concentrated e L u x := by
  by_contra hn
  let T := P.all.filter (fun w => ¬ (Ignores e L u w ∨ Concentrated e L u w))
  obtain ⟨z,hz,hm⟩ := T.exists_min_image P.rank ⟨x,mem_filter.mpr ⟨hw,hn⟩⟩
  obtain ⟨hz',h⟩ := mem_filter.mp hz
  apply h
  rcases P.mem_all.mp hz' with hi|hg
  · obtain ⟨i,rfl⟩ := mem_base.mp hi
    obtain ⟨⟨j,v⟩,rfl⟩ := e.surjective i
    by_cases he : j = u
    · exact Or.inr (by intro p _ a _; simp [source,he])
    exact Or.inl (by intro p q _ _ a _; simp [source,he])
  have ih (y) (hy : y ∈ P.args z) : Ignores e L u y ∨ Concentrated e L u y := by
    by_contra hn
    exact (P.lower hg hy).not_ge (hm y (mem_filter.mpr ⟨P.source hg hy,hn⟩))
  by_cases ha : ∀ x ∈ P.args z, Ignores e L u x
  · exact Or.inl (fun p q hp hq a hh => same hg (fun y hy => ha y hy _ _ hp hq _ hh))
  push Not at ha
  obtain ⟨w,hw',hh⟩ := ha
  have hf := (ih _ hw').resolve_left hh
  have he (y) (hy : y ∈ P.args z) : Concentrated e L u y :=
    (ih _ hy).elim (fixed_control hc hg hw' hh hf hy) id
  exact Or.inr (fun p hp a ha => same hg (fun y hy => he _ hy p hp _ ha))

end QGCT.Gap.PairTests
