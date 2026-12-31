module

public import QGCT.Quantum.RoutingCycle

/-!
# Completing a prescribed arc while avoiding specified neighborhoods

Each row may have its own forbidden set. The condition is sufficient
for a single spanning cycle and does not just supply a permutation.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {U : Type} [DecidableEq U] {π : Perm U} {R D : Finset U} {a b x y : U}

/-- At every stage some remaining row forbids fewer heads than there
are legal partner paths. The first argument is the number of initially
unassigned tails. -/
def Budget (n : ℕ) (D : Finset U) (F : U → Finset U) : Prop :=
  ∀ X ⊆ D, X.Nonempty → ∃ x ∈ X, (F x).card + D.card - X.card + 2 ≤ n

variable {F : U → Finset U} {n : ℕ}

lemma Budget.next (h : Budget n D F) (hx : x ∈ D) : Budget (n-1) (D.erase x) F := by
  intro X hs hn
  obtain ⟨y,hy,he⟩ := h X (hs.trans (erase_subset _ _)) hn
  refine ⟨y,hy,?_⟩
  have := card_le_card hs
  have hh := card_pos.mpr hn
  rw [card_erase_of_mem hx] at this ⊢
  omega

omit [DecidableEq U] in
lemma uniform {q : ℕ} (hq : D.card + q + 1 ≤ n)
    (hf : ∀ x ∈ D, (F x).card ≤ q) : Budget n D F := by
  rintro X hs ⟨x,hx⟩
  have := hf x (hs hx)
  have := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  have := card_le_card hs
  exact ⟨x,hx,by omega⟩

theorem Paths.route (h : Paths π R) (hr : R.Nonempty) (hs : D ⊆ R)
    (hb : Budget R.card D F) :
    ∃ ρ : Perm U, ρ.IsCycleOn Set.univ ∧ (∀ a ∉ R, ρ a = π a) ∧
      ∀ x ∈ D, ρ x ∉ F x := by
  induction D using Finset.strongInductionOn generalizing π R with
  | _ D ih =>
    rcases eq_empty_or_nonempty D with he|hd
    · obtain ⟨ρ,hρ,ht⟩ := h.complete hr
      exact ⟨ρ,hρ,ht,by simp [he]⟩
    obtain ⟨x,hx,hq⟩ := hb D Subset.rfl hd
    have hc : (F x).card < ((R.erase x).image π).card := by
      rw [card_image_of_injective _ π.injective,card_erase_of_mem (hs hx)]
      omega
    obtain ⟨_,he,hf⟩ := exists_mem_notMem_of_card_lt_card hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨hn,hy'⟩ := mem_erase.mp hy
    have hb' : Budget (R.erase x).card (D.erase x) F := by
      rw [card_erase_of_mem (hs hx)]
      exact hb.next hx
    obtain ⟨ρ,hρ,ht,hm⟩ := ih (D.erase x) (erase_ssubset hx)
      (h.merge (hs hx) hy' hn.symm) ⟨y,hy⟩ (erase_subset_erase x hs) hb'
    refine ⟨ρ,hρ,fun a ha => (ht _ (fun h => ha (mem_of_mem_erase h))).trans
      (unchanged (hs hx) hy' ha),?_⟩
    intro z hz
    by_cases he : z = x
    · subst z
      rwa [ht _ (notMem_erase _ _),at_start]
    exact hm z (mem_erase.mpr ⟨he,hz⟩)

theorem prescribed [Fintype U] (ne : a ≠ b) (ha : a ∉ D)
    (hb : Budget (Fintype.card U - 1) D F) :
    ∃ ρ : Perm U, ρ.IsCycleOn Set.univ ∧ ρ a = b ∧ ∀ x ∈ D, ρ x ∉ F x := by
  let R := (univ : Finset U).erase a
  have hb' : Budget R.card D F := by simpa [R,card_erase_of_mem] using hb
  have hs : D ⊆ R := fun x hx => mem_erase.mpr ⟨ne_of_mem_of_not_mem hx ha,mem_univ _⟩
  have h := (start U).merge (mem_univ a) (mem_univ b) ne
  obtain ⟨ρ,hρ,ht,hf⟩ := h.route ⟨b,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩ hs hb'
  exact ⟨ρ,hρ,(ht a (notMem_erase _ _)).trans (at_start _ _ _),hf⟩

end QGCT.Quantum.Routing
