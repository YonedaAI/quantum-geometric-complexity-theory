module

public import QGCT.Quantum.OutletSurvival

/-!
# The outer region pays for direct exits and singleton inputs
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

lemma used_slots (D : Frame C A π) (U : Finset (Fin C.size)) :
    (U.biUnion fun g => (D.form g).deps).card ≤
      U.card + (U.filter fun g => g ∈ D.binary).card := by
  have hs (g) : (D.form g).deps.card ≤ 1 + if g ∈ D.binary then 1 else 0 := by
    by_cases h : g ∈ D.binary
    · rw [ite_eq_left h]
      exact (D.form g).card_deps
    rw [ite_eq_right h]
    have h' := mt (D.mem_binary (g:=g)).mpr h
    cases he : D.form g with
    | pass p => cases p <;> simp [Form.deps,Atom.deps]
    | pair => simp [he,Form.binary] at h'
  refine card_biUnion_le.trans ?_
  exact (sum_le_sum fun g (_ : g ∈ U) => hs g).trans (by
    simp [sum_add_distrib]
    exact card_le_card fun _ h => mem_filter.mpr (mem_inter.mp h))

def exceptions (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (t : ℕ) := insert D.out (D.heavy k ∪ D.rim k X Y t)

lemma outer_next (hu : g ∈ D.exterior k X Y τ) (hb : g ∈ D.binary)
    (he : g ∉ D.exceptions k X Y τ) :
    ∃ q ∈ D.exterior k X Y τ, q ∈ D.exits g := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hu
  simp only [exceptions,mem_insert,mem_union,not_or] at he
  have hl : D.localGate k g := ⟨hb,he.1,le_of_not_gt fun h =>
    he.2.1 (mem_filter.mpr ⟨D.binary_subset hb,h⟩)⟩
  by_contra! h
  apply he.2.2
  refine mem_sdiff.mpr ⟨chamber_step.mpr ⟨hg,hl,?_⟩,hn⟩
  intro q hq
  by_contra e
  obtain ⟨hat,hne⟩ := notMem_union.mp e
  exact h _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨live_exit hq,hat⟩,hne⟩) hq

theorem Escapes.outer (a : D.Escapes k P X Y τ) :
    (D.leaving k X Y τ).card + (D.singles k X Y).card ≤
    (D.exterior k X Y τ).card + (D.heavy k).card + (D.rim k X Y τ).card + 1 := by
  let F := D.leaving k X Y τ
  let R := D.exterior k X Y τ
  let H := R.filter fun g => g ∈ D.binary
  let M := H \ D.exceptions k X Y τ
  let S := D.singles k X Y
  have h₁ : Disjoint F M := by
    apply disjoint_left.mpr
    intro g hg hm
    obtain ⟨hu,_⟩ := mem_filter.mp (mem_sdiff.mp hm).1
    exact (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_filter.mp hg).1
  have h₂ : Disjoint ((F ∪ M).image (Wire.gate : Fin C.size → Wire n C.size))
      (S.image Wire.input) := by
    apply disjoint_left.mpr
    intro w hw hu
    obtain ⟨_,_,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,e⟩ := mem_image.mp hu
    cases e
  have h₃ : (F ∪ M).image Wire.gate ∪ S.image Wire.input ⊆
      R.biUnion (fun g => (D.form g).deps) := by
    apply union_subset
    · apply image_subset_iff.mpr
      intro q hq
      apply mem_biUnion.mpr
      rcases mem_union.mp hq with h|h
      · obtain ⟨r,hr,he⟩ := (mem_filter.mp h).2
        exact ⟨r,hr,feeds he⟩
      obtain ⟨hu,hn⟩ := mem_sdiff.mp h
      obtain ⟨ht,hb⟩ := mem_filter.mp hu
      obtain ⟨r,hr,he⟩ := outer_next ht hb hn
      exact ⟨r,hr,feeds he⟩
    exact image_subset_iff.mpr fun _ h => mem_biUnion.mpr (a.single h)
  have h := (card_le_card h₃).trans (D.used_slots R)
  have h₄ : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
    fun _ _ e => Wire.gate.inj e
  have h₅ : Function.Injective (Wire.input : Fin n → Wire n C.size) :=
    fun _ _ e => Wire.input.inj e
  rw [card_union_of_disjoint h₂,card_image_of_injective _ h₄,
    card_image_of_injective _ h₅,card_union_of_disjoint h₁] at h
  have hh : H.card ≤ M.card + (D.exceptions k X Y τ).card := card_le_card_sdiff_add_card
  have he : (D.exceptions k X Y τ).card ≤ (D.heavy k).card + (D.rim k X Y τ).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  change F.card + M.card + S.card ≤ R.card + H.card at h
  change F.card + S.card ≤ R.card + _ + _ + 1
  omega

end Frame
end QGCT.Quantum.Residual
