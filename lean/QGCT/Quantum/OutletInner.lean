module

public import QGCT.Quantum.OutletOuter
public import QGCT.Quantum.CanopyTerminal

/-!
# The inner trees cost four operations per five direct arrivals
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


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

variable {ρ : ℕ}

def trapped (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (τ : ℕ) :=
  D.frontline k X Y \ D.leaving k X Y τ

lemma chamber_closed (hg : g ∈ D.chamber k X Y τ) (hh : h ∈ D.exits g)
    (hr : h ∈ D.rest k X Y) : h ∈ D.chamber k X Y τ := by
  cases τ with
  | zero => simp [chamber] at hg
  | succ t =>
    have he := (chamber_step.mp hg).2.2 hh
    exact chamber_mono ((mem_union.mp he).resolve_left (mem_sdiff.mp hr).2)

lemma chamber_zone (a : D.Dense k P X Y ρ) (hρ : ρ ≤ 6) :
    D.Zone k P X Y ρ (D.trapped k X Y τ ∪ D.chamber k X Y τ) := by
  refine ⟨a,union_subset (sdiff_subset.trans (D.front_sub _ _ _))
    ((D.chamber_sub _ _ _ _).trans sdiff_subset),hρ,?_⟩
  intro g hg hr hh
  apply mem_union_right
  rcases mem_union.mp hg with ht|hu
  · by_contra he
    obtain ⟨hf,hn⟩ := mem_sdiff.mp ht
    exact hn (mem_filter.mpr ⟨hf,_,mem_sdiff.mpr ⟨hr,he⟩,hh⟩)
  exact chamber_closed hu hh hr

theorem Dense.chamber_cost (a : D.Dense k P X Y ρ) (hρ : ρ ≤ 6) (τ : ℕ) :
    ρ*(D.trapped k X Y τ).card ≤ (ρ+1)*(D.chamber k X Y τ).card := by
  have hz := chamber_zone (τ:=τ) a hρ
  have h := hz.estimate (S:=∅) (by simp)
  have hd : Disjoint (D.trapped k X Y τ) (D.chamber k X Y τ) :=
    disjoint_left.mpr fun _ he hc =>
      (mem_sdiff.mp (D.chamber_sub _ _ _ _ hc)).2 (mem_sdiff.mp he).1
  have he : (D.trapped k X Y τ ∪ D.chamber k X Y τ) ∩ D.frontline k X Y =
      D.trapped k X Y τ := by
    refine Subset.antisymm ?_ (subset_inter subset_union_left sdiff_subset)
    intro g hg
    obtain ⟨hu,hf⟩ := mem_inter.mp hg
    exact (mem_union.mp hu).resolve_right fun hc =>
      (mem_sdiff.mp (D.chamber_sub _ _ _ _ hc)).2 hf
  rw [he,card_empty,card_union_of_disjoint hd] at h
  linarith only [h]

theorem Escapes.structural (a : D.Escapes k P X Y τ) (b : D.Dense k P X Y 4) :
    19*(D.selected k X Y).card ≤ 5*D.live.card + 14*(D.singles k X Y).card +
      7*(D.heavy k).card + 5*(D.rim k X Y τ).card + 5 := by
  have h₁ := a.leaves
  have h₂ := a.outer
  have h₃ := b.chamber_cost (by decide) τ
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

end Frame
end QGCT.Quantum.Residual
