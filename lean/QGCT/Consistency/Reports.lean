module

public import QGCT.Consistency.Observable

/-!
# Charging the primaries seen only through direct reports

A primary is eligible if it is unreported and some immediate
reader is also unreported. Among the other primaries, a lone
reader carries the primary and cannot read another selected
variable. Every remaining primary has at least two readers.
Thus each report pays for at most one ineligible primary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


def Eligible (D : Finset (Node n)) (O : Finset (Bit n)) (i : Fin n) :=
  primary i ∉ O ∧ ∃ g ∈ D, primary i ∈ g.args ∧ g.out ∉ O

def weight (D : Finset (Node n)) (i : Fin n) :=
  if (reads D (primary i)).card = 1 then 2 else 1

def immediate (A : Finset (Fin n)) (g : Node n) := A.filter fun i => primary i ∈ g.args

theorem weight_le (hf : Produces D O) (hs : Sees O f) (hp : Rich f A)
    (hn : 2 ≤ A.card) (hb : B ⊆ A) (ho : ∀ i ∈ B, primary i ∉ O)
    (hg : g ∈ D) :
    ∑ i ∈ immediate B g, weight D i ≤ 2 := by
  by_cases hu : ∃ i ∈ immediate B g, (reads D (primary i)).card = 1
  · obtain ⟨i,hi,h₁⟩ := hu
    obtain ⟨hi',ha⟩ := mem_filter.mp hi
    have hr : reads D (primary i) = {g} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hg,ha⟩ : g ∈ reads D (primary i)))
      (by rw [card_singleton]; exact h₁.le)).symm
    have hw := ((origin _ _ _).advance hf hs (ho _ hi') (hp.pairs.alive hn (hb hi')) hr).1.signed
    have he : immediate B g = {i} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hi)
      intro j hj
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      apply mem_singleton.mpr
      by_contra hne
      exact (hp i (hb hi') j (hb hj) (Ne.symm hne)).not_arg hw (Signed.input _ _) h
    simp [he,weight,h₁]
  have hu' (i) (hi : i ∈ immediate B g) : weight D i = 1 :=
    ite_eq_right (fun h => hu ⟨i,hi,h⟩)
  have hh : (immediate B g).image primary ⊆ g.args :=
    image_subset_iff.mpr fun _ h => (mem_filter.mp h).2
  have hh := (card_le_card hh).trans (card_args g)
  rw [card_image_of_injective _ (primary_injective n)] at hh
  exact (sum_congr rfl hu').trans_le (by simpa using hh)

theorem read_count (hf : Produces D O) (hs : Sees O f) (hp : Rich f A)
    (hn : 2 ≤ A.card) (hb : B ⊆ A) (ho : ∀ i ∈ B, primary i ∉ O)
    (hg : ∀ i ∈ B, reads D (primary i) ⊆ T) (ht : T ⊆ D) : B.card ≤ T.card := by
  let pay := fun (i : Fin n) (g : Node n) => if primary i ∈ g.args then weight D i else 0
  have lo (i) (hi : i ∈ B) : 2 ≤ ∑ g ∈ T, pay i g := by
    have he : T.filter (fun g => primary i ∈ g.args) = reads D (primary i) := by
      apply Subset.antisymm
      · exact filter_subset_filter _ ht
      intro g hg'
      exact mem_filter.mpr ⟨hg i hi hg',(mem_filter.mp hg').2⟩
    have hn := card_pos.mpr ((origin _ _ _).exits hf hs (ho _ hi) (hp.pairs.alive hn (hb hi)))
    unfold pay
    rw [←sum_filter,he,sum_const,smul_eq_mul,weight]
    split <;> omega
  have hi (g) (hg : g ∈ T) : ∑ i ∈ B, pay i g ≤ 2 := by
    unfold pay
    rw [←sum_filter]
    exact weight_le hf hs hp hn hb ho (ht hg)
  have h := sum_le_sum lo
  rw [sum_comm] at h
  have h' := h.trans (sum_le_sum hi)
  simp only [sum_const,smul_eq_mul] at h'
  omega

theorem exempt (hd : Core D O) (hs : Sees O f) (hp : Rich f A)
    (hn : 2 ≤ A.card) : (A.filter (fun i => ¬ Eligible D O i)).card ≤ O.card := by
  let U := A.filter fun i => ¬ Eligible D O i
  let P := U.filter fun i => primary i ∈ O
  let T := D.filter fun g => g.out ∈ O
  have ht : T ⊆ D := filter_subset _ _
  have hb : U \ P ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have ho (i) (hi : i ∈ U \ P) : primary i ∉ O := fun h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have hg (i) (hi : i ∈ U \ P) : reads D (primary i) ⊆ T := by
    intro g hh
    obtain ⟨hg,hu⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨hg,?_⟩
    by_contra h
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 ⟨ho i hi,g,hg,hu,h⟩
  have h := read_count hd.live hs hp hn hb ho hg ht
  have hdis : Disjoint (P.image primary) (T.image Node.out) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hw
    exact hd.fresh (ht hg) (Or.inl (image_mono primary (subset_univ _) hv))
  have he : P.image primary ∪ T.image Node.out ⊆ O :=
    union_subset (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
      (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)
  have hi : Set.InjOn (Node.out (n := n)) ↑T :=
    fun _ h _ h' he => hd.inj (ht h) (ht h') he
  have hh := card_le_card he
  rw [card_union_of_disjoint hdis,card_image_of_injective _ (primary_injective n),
    card_image_of_injOn hi] at hh
  have := card_sdiff_add_card_eq_card (show P ⊆ U from filter_subset _ _)
  change U.card ≤ _
  omega

end QGCT.Consistency.Pruning.Observer
