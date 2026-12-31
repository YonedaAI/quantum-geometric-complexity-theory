module

public import QGCT.Gap.ExactOrSections

/-!
# The positive count is a refund on both resources

A blocked gate incident to an outside argument saves
a unit beyond the fanout count. This includes a gate
forced by a single controlling parent and a gate flat
on every exterior input.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

theorem charge_bound (A : Book n) (ρ : Slice n r) (hz : z ∈ P.gates) :
    (goodSet P A ρ ∩ P.args z).card + charge P A ρ z + waste P A ρ z ≤
      1 + if Good P A ρ z then 1 else 0 := by
  obtain ⟨x,y,hn,he,_⟩ := P.valid _ hz
  rw [goodSet,intersect_card P _ hz hn he]
  by_cases h : silent P A ρ z
  · have hg := h.good hz
    rw [charge,ite_eq_left h,ite_eq_left hg]
    by_cases hx : Good P A ρ x <;> by_cases hy : Good P A ρ y <;>
      simp [waste,he,hx,hy] <;> split <;> decide
  have hb : ¬blocked P A ρ z := fun hb => h (Or.inl hb)
  have hm : ¬(Good P A ρ x ∧ Good P A ρ y) := fun hm => h (Or.inr (by simp [he,hm.1,hm.2]))
  rw [charge,ite_eq_right h]
  by_cases hx : Good P A ρ x <;> by_cases hy : Good P A ρ y <;>
    simp [waste,openCost,hb,he,hx,hy] at hm ⊢

theorem total_bound (P : Scheme D) (A : Book n) (ρ : Slice n r) :
    (∑ x ∈ goodSet P A ρ, P.degree x) + (∑ z ∈ P.gates, charge P A ρ z) +
      (∑ z ∈ P.gates, waste P A ρ z) ≤ P.gates.card + (P.gates.filter (Good P A ρ)).card := by
  have h := sum_le_sum (s:=P.gates) fun z hz => charge_bound A ρ hz
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,sum_const,
    smul_eq_mul,mul_one,← Net.sum_degrees] at h
  exact h

def warned (P : Scheme D) (A : Book n) (ρ : Slice n r)
    (e : Vertex ⊕ Fin r ≃ Fin n) :=
  (alerts P A ρ).image (fun j => source (e (.inr j)))

theorem warned_subset (P : Scheme D) (A : Book n) (ρ : Slice n r)
    (e : Vertex ⊕ Fin r ≃ Fin n) : warned P A ρ e ⊆ hiddenInputs e ρ :=
  by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mp hj).1

theorem warned_count (P : Scheme D) (A : Book n) (ρ : Slice n r)
    (e : Vertex ⊕ Fin r ≃ Fin n) : (warned P A ρ e).card = (alerts P A ρ).card :=
  card_image_of_injective _ (fun _ _ h => Sum.inr.inj (e.injective (injective h)))

theorem accounting (A : Book n) (hg : g (ground r) = false)
    (ht : P.Trimmed f) (hm : Sections e f g) (p : Row) :
    let ρ := cofactor e g hg p
    (alerts P A ρ).card + (∑ z ∈ P.gates, charge P A ρ z) + 6 +
      positive P A ρ ≤ P.gates.card := by
  let ρ := cofactor e g hg p
  let I := letters e ∪ warned P A ρ e
  have hi : I ⊆ base n := by
    apply union_subset (letter_base e)
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_base.mpr ⟨_,rfl⟩
  have hc : ∀ x ∈ I, Good P A ρ x := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact .flat (by intro s; simp [source,ρ,cofactor])
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hj).2
  let V := I ∪ P.gates.filter (Good P A ρ)
  have hv : V ⊆ goodSet P A ρ := by
    intro x hx
    rcases mem_union.mp hx with ha|hg
    · exact mem_filter.mpr ⟨P.inp (hi ha),hc _ ha⟩
    exact mem_filter.mpr ((mem_filter.mp hg).imp_left (fun hz => P.node hz))
  have hw (x) (hx : x ∈ V) (hn : x ≠ f) : (P.users x).Nonempty := by
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact letter_user ht hm.visible (mem_union_left _ h) hn
      exact hm.hidden ht (warned_subset _ _ _ _ h)
    exact letter_user ht hm.visible (mem_union_right _ (mem_filter.mp h).1) hn
  have hd : Disjoint I (P.gates.filter (Good P A ρ)) :=
    disjoint_left.mpr (fun _ hx hg => P.fresh _ (mem_filter.mp hg).1 (hi hx))
  have hh := degree_budget P _ _ _ hv hw
  have he : V.card = 7 + (alerts P A ρ).card + (P.gates.filter (Good P A ρ)).card := by
    rw [show V = I ∪ P.gates.filter (Good P A ρ) from rfl,card_union_of_disjoint hd]
    unfold I
    rw [card_union_of_disjoint ((hidden_disjoint e ρ).mono_right (warned_subset P A ρ e)),
      letter_count,warned_count]
  have hu := total_bound P A ρ
  change (alerts P A ρ).card + (∑ z ∈ P.gates, charge P A ρ z) + 6 +
    positive P A ρ ≤ P.gates.card
  unfold positive
  omega

end QGCT.Gap.PairTests.Isolation.ExactOr
