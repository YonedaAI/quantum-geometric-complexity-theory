module

public import QGCT.Consistency.Anchor

/-!
# Distinct charged wires for the residual circuit

Each selected input has an exit equal to the output or read by
at least two gates. A pair with two jointly sensitive points of
opposite input parity cannot use the same exit. All gates and
selected input wires still receive one unit of baseline charge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


theorem endpoint (hf : f ∈ Span (basis n) D) (hi : i ∈ A) (ha : ∃ x, Active f i x) :
    ∃ v ∈ wires A D, Signed f i v ∧ (f = v ∨ 2 ≤ (reads D v).card) := by
  let sets := (wires A D).powerset.filter fun P => ∃ v, Anchor f D i P v
  have hs : sets.Nonempty := by
    refine ⟨{primary i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ?_),
      primary i,origin f D i⟩⟩
    exact mem_union_left _ (mem_image_of_mem primary hi)
  obtain ⟨P,hP,hm⟩ := exists_max_image sets Finset.card hs
  obtain ⟨hp,v,hv⟩ := mem_filter.mp hP
  have hw := mem_powerset.mp hp
  refine ⟨v,hw hv.last,hv.signed,?_⟩
  by_cases he : f = v
  · exact Or.inl he
  right
  have hn := card_pos.mpr (hv.exits hf he ha)
  by_contra hl
  obtain ⟨g,hg⟩ := card_eq_one.mp (show (reads D v).card = 1 by omega)
  have hd := (mem_filter.mp (show g ∈ reads D v by simp [hg])).1
  obtain ⟨hh,hg'⟩ := hv.advance hf he ha hg
  have hq : insert g.out P ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨?_,hw⟩),_,hh⟩
    exact mem_union_right _ (mem_image_of_mem _ hd)
  have := hm _ hq
  rw [card_insert_of_notMem hg'] at this
  omega

theorem total (V : Finset (Bit n)) (D : Finset (Node n)) :
    ∑ v ∈ V, (reads D v).card ≤ 2*D.card := by
  have he (v) : (reads D v).card = ∑ g ∈ D, if v ∈ g.args then 1 else 0 := by
    rw [←sum_filter]
    simp [reads]
  simp_rw [he]
  rw [sum_comm,show 2*D.card = ∑ _ ∈ D, (2:ℕ) by simp [mul_comm]]
  apply sum_le_sum
  intro g hg
  rw [sum_ite_mem]
  have h := card_le_card (show V ∩ g.args ⊆ g.args from inter_subset_right)
  have : g.args.card ≤ 2 := by
    cases g with
    | flip => simp [Node.args]
    | pair a u v =>
      simpa [Node.args] using card_insert_le u ({v} : Finset (Bit n))
  simp only [sum_const,smul_eq_mul,mul_one]
  omega

theorem wire_count (hD : Essential (basis n) D f) (A : Finset (Fin n)) :
    (wires A D).card = A.card + D.card := by
  have hd : Disjoint (A.image primary) (D.image Node.out) := by
    apply disjoint_left.mpr
    intro v hv he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    exact hD.fresh hg (Or.inl (image_mono primary (subset_univ _) hv))
  rw [wires,card_union_of_disjoint hd,card_image_of_injective _ (primary_injective n),
    card_image_of_injOn]
  intro g hg h hh he
  exact of_not_not (fun hn => hD.distinct hg hh hn he)

def Pairs (f : Bit n) (A : Finset (Fin n)) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Cross f i j

theorem Pairs.alive (h : Pairs f A) (hs : 2 ≤ A.card) (hi : i ∈ A) :
    ∃ x, Active f i x := by
  obtain ⟨j,hj,hij⟩ := exists_mem_ne hs i
  obtain ⟨x,hx,_⟩ := h i hi j hj hij.symm false
  exact ⟨x,hx⟩

end QGCT.Consistency.Pruning
