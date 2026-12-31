module

public import QGCT.Quantum.CrestCharges

/-!
# The color of an overlapping exit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}
    {U V : Finset (Fin C.size)} {t l : Fin C.size} {α β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

lemma represented (hi : i ∈ T) : ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  choose! f hf hp using a.leaves
  have h₁ : Set.InjOn f (↑U : Set (Fin C.size)) := by
    intro g hg h hh eq
    obtain ⟨w,hw⟩ := hp _ hg
    obtain ⟨p,hp⟩ := hp _ hh
    rw [eq] at hw
    exact a.same_gate (a.targets (hf _ hh)) hw hp
  have he := eq_of_subset_of_card_le (image_subset_iff.mpr hf)
    (by rw [card_image_of_injOn h₁,a.inputs,a.four])
  obtain ⟨g,hg,e⟩ := mem_image.mp (show i ∈ U.image f by rw [he];exact hi)
  exact ⟨g,hg,e ▸ hp _ hg⟩

lemma returned (hg : g ∈ F ∩ D.marks T) : ∃ i p, D.Pair g (!b) (.input i) p := by
  obtain ⟨hf,hg⟩ := mem_inter.mp hg
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
  obtain ⟨h,hh,w,hp⟩ := a.represented hi
  have hn := ne_of_mem_of_not_mem hh (disjoint_left.mp a.separate hf)
  exact ⟨i,a.other (mem_sdiff.mp (a.targets hi)).1 ⟨hp.left,hr,hn⟩ hp⟩

lemma outside (hg : g ∈ F) (hp : D.Pair g b (.input i) w) : g ∉ D.marks T := by
  intro h
  obtain ⟨_,_,ht⟩ := a.returned (mem_inter.mpr ⟨hg,h⟩)
  have := hp.bit ht
  cases b <;> cases this

lemma not_equal (hg : g ∈ F) (hp : D.Pair g b (.input i) w)
    (hh : h ∈ F ∩ D.marks T) (hv : v ∈ D.exits g) (he : q ∈ D.exits h) : v ≠ q := by
  obtain ⟨j,p,hq⟩ := a.returned hh
  rintro rfl
  obtain ⟨α,ha,t,ht⟩ := front (a.direct hg)
  obtain ⟨β,hb,l,hl⟩ := front (a.direct (mem_inter.mp hh).1)
  obtain ⟨c,u,hu⟩ := a.pair ha ht
  obtain ⟨d,f,hf⟩ := a.pair hb hl
  obtain ⟨_,h₁⟩ := a.successor ha ht hu hv
  obtain ⟨_,h₂⟩ := a.successor hb hl hf he
  rw [hu.bit hp] at h₁
  rw [hf.bit hq] at h₂
  have := h₁.bit h₂
  cases b <;> cases this

lemma third (hg : g ∈ F) (h₀ : ∀ t ∈ U, t < g) (hh : h ∈ D.exits g)
    (hf : D.FixedAt (8*P) T b 5 (.gate h) b) :
    ∃ v ∈ extra D P Y T b V F, h < v := by
  have hu := (safe_front (a.direct hg)).step hh
  obtain ⟨v,hv⟩ := a.exit hu.clear
  have hs := hu.step hv
  have hr := a.gate_out hg hh
  have h₁ : v ∉ V := fun hv' => (mem_sdiff.mp hr).2
    ((mem_union.mp (a.prior _ hv' _ hv)).resolve_left
      (fun e => (mem_sdiff.mp (mem_sdiff.mp hr).1).2 (a.upper e)))
  have h₂ : v ∉ F := by
    intro e
    obtain ⟨i,_,c,w,hw,hp⟩ := a.gate_rule e
    have he := feeds hv
    rw [hp.deps] at he
    have eq : h = w := by simpa using he
    exact (mem_sdiff.mp hr).2 (eq.symm ▸ hw)
  by_cases hm : v ∈ D.marks T
  · obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hm
    obtain ⟨_,hp'⟩ := a.two hs.clear.mass hv hp (by simp)
    have hf₁ := hp'.constant a.grade hf (D.raw _ _ hi)
    obtain ⟨u,he⟩ := a.exit hs.clear
    have hr := a.external (marked_front a.targets (mem_biUnion.mpr ⟨_,hi,hp⟩)) he
    have ht := (exit_lt hv).trans (exit_lt he)
    have h₃ : u ∉ V := fun e => ((exit_lt hh).trans (exit_lt hv)).not_ge
      (h₀ _ ((mem_union.mp (a.prior _ e _ he)).resolve_right h₁)).le
    exact ⟨u,a.away (mem_sdiff.mpr ⟨hr,h₃⟩)
      (a.grade.earn (hs.step he).clear he hf₁ (by decide)),ht⟩
  exact ⟨v,mem_sdiff.mpr ⟨a.grade.earn hs.clear hv hf (by decide),
    notMem_union.mpr ⟨notMem_union.mpr ⟨hm,h₂⟩,h₁⟩⟩,exit_lt hv⟩

end Quad

end QGCT.Quantum.Residual.Frame
