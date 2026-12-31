module

public import QGCT.Quantum.CompanionSites

/-!
# An isolated NOT output cannot enter another isolated reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {D : Frame C A (fun _ => True)} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

/-- Demand one spare local context, so a separate NOT equation can be
activated at the same time as a singleton reader's outgoing guards. -/
def flexible (D : Frame C A (fun _ => True)) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  ∀ i ∈ D.selected k X Y, ∀ Q : Finset (Fin n), i ∉ Q → Q.card ≤ k*P+P+1 →
    ∀ z : BitString n, ∃ x y, Fixed x z Q ∧ Varies x y {i} ∧ sig C D.out x ≠ sig C D.out y

lemma Pair.block {x : BitString n} (h : D.Pair g b p w)
    (hx : Fixed x D.z (D.context g)) (he : traceAt C x p = b) : sig C g x = b := by
  rw [sig,← D.explain _ (D.binary_subset h.binary) _ trivial hx]
  rcases h with f|f
  · rw [f,merge_eval,he,merge_forces]
  rw [f,merge_eval,merge_comm,he,merge_forces]

namespace Regular

variable (a : D.Regular k P X Y)

include a

lemma side_pair (hi : i ∈ D.singles k X Y) (hg : D.marker i ∈ D.exits g) :
    i ∈ D.solo k ∧ ∃ b, D.Pair (D.marker i) b (.gate g) (.input i) := by
  have hh := (mem_filter.mp hi).1
  obtain ⟨b,hb⟩ := a.two (a.marker_safe hi).clear.mass hg (a.marker_read hi) (by simp)
  exact ⟨mem_filter.mpr ⟨active_selected hh,affordable hh,_,hb.binary,a.singled hi⟩,b,hb⟩

lemma side_mem (hg : h ∈ D.sites k X Y) (hh : h ∈ D.exits g) :
    g ∈ D.companions (D.solo k) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  exact mem_biUnion.mpr ⟨i,(a.side_pair hi hh).1,mem_filter.mpr ⟨mem_univ _,feeds hh⟩⟩

lemma no_inverter (hf : D.flexible k P X Y) (hn : g ∈ D.inverters k X Y)
    (hg : h ∈ D.sites k X Y) (hh : h ∈ D.exits g) : False := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  obtain ⟨hi',b,hb⟩ := a.side_pair hi hh
  obtain ⟨j,hj,hj',he⟩ := a.negative hn
  have hne : i ≠ j := by
    intro eq
    have h := a.marker_read hi
    rw [eq,hj'] at h
    exact (exit_lt hh).ne ((mem_singleton.mp h).symm.trans (congrArg D.marker eq.symm))
  let Q := D.locks i ∪ D.context g
  have hQ : Disjoint Q D.active :=
    disjoint_union_left.mpr ⟨D.locked_free _,D.free _⟩
  have h₁ : i ∉ insert j Q := fun h =>
    (mem_insert.mp h).elim hne fun e => disjoint_left.mp hQ e (D.solo_sub _ hi')
  have h₂ : (insert j Q).card ≤ k*P+P+1 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (D.lock_cost a.bound (D.solo_cap hi')) (a.bound g))) _)
  obtain ⟨x,y,hz,hv,ho⟩ :=
    hf i (mem_filter.mp hi).1 _ h₁ h₂ (Function.update D.z j (!b))
  have hjx : x j = !b := by simpa using hz j (mem_insert_self _ _)
  have hjy : y j = !b :=
    (hv _ (notMem_singleton.mpr hne.symm)).symm.trans hjx
  have hx : Fixed x D.z Q := by
    intro r hr
    have hrj := ne_of_mem_of_not_mem hr
      (show j ∉ Q from fun h => disjoint_left.mp hQ h (active_selected (mem_filter.mp hj).1))
    exact (hz _ (mem_insert_of_mem hr)).trans (Function.update_of_ne hrj _ _)
  have hxg : Fixed x D.z (D.context g) := fun _ h => hx _ (mem_union_right _ h)
  have hya : Varies x y D.active := fun r hr => hv _ (fun h =>
    hr (mem_singleton.mp h ▸ D.solo_sub _ hi'))
  have hxv (u : BitString n) (hu : Fixed u D.z (D.context g)) (he' : u j = !b) :
      traceAt C u (.gate g) = b := by
    rw [← D.explain _ (mem_sdiff.mp (a.site_info (mem_sdiff.mp hn).1).2.1).1
      _ trivial hu,he]
    change (!u j) = b
    rw [he',Bool.not_not]
  obtain ⟨h₃,h₄,h₅⟩ := D.singleton_change hi' hv (fun _ h => hx _ (mem_union_left _ h)) ho
  exact h₅ ((hb.block h₃ (hxv _ hxg hjx)).trans
    (hb.block h₄ (hxv _ (D.fixed_other hya hxg) hjy)).symm)

end Regular

end Frame
end QGCT.Quantum.Residual
