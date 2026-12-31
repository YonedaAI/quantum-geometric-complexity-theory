module

public import QGCT.Gap.PairBoundary

/-!
# Counting uses over a union of singleton signals

A set of singleton probes selects one region of the network.
All gates inside and all specified exits need predecessors in
that region. Count the required uses, discounting only the
selected primary inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {G : Pattern V n} {x y z f : Wire n} {i j : V}
variable {P : Scheme (rows G.coord)}


variable {S T J : Finset V}

def region (P : Scheme (rows G.coord)) (S : Finset V) :=
  P.all.filter fun x => ∃ i ∈ S, Lit G i x

@[simp] theorem mem_region : x ∈ region P S ↔ x ∈ P.all ∧ ∃ i ∈ S, Lit G i x := mem_filter

theorem exit_bound {D : Finset (Wire n)}
    (he : ∀ d ∈ D, d ∈ P.gates ∧ d ∉ region P S ∧ ∃ x ∈ P.args d, x ∈ region P S) :
    D.card ≤ S.card + ∑ x ∈ region P S, P.excess x := by
  let U := region P S
  let R := S.image (fun i => source (G.coord i))
  let A := U \ R
  have ha (z : Wire n) (hz : z ∈ A ∪ D) : z ∈ P.gates ∧ ∃ u ∈ P.args z, u ∈ U := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨hh,hn⟩ := mem_sdiff.mp h
      obtain ⟨hw,i,hi,hl⟩ := mem_region.mp hh
      have hg := (P.mem_all.mp hw).resolve_left
        (fun hu => hn (mem_image.mpr ⟨i,hi,((live_origin P i).input _ hu hl).symm⟩))
      obtain ⟨u,hu,hv⟩ := (live_origin P i).gate _ hg hl
      exact ⟨hg,u,hu,mem_region.mpr ⟨P.source hg hu,i,hi,hv⟩⟩
    exact ⟨(he _ h).1,(he _ h).2.2⟩
  have hd : Disjoint A D :=
    disjoint_left.mpr fun _ h hz => (he _ hz).2.1 (mem_sdiff.mp h).1
  have hl : (A ∪ D).card ≤ ∑ x ∈ U, P.degree x := by
    rw [P.sum_degrees]
    apply le_trans _ (sum_le_sum_of_subset (f := fun z => (U ∩ P.args z).card)
      (show A ∪ D ⊆ P.gates from fun z hz => (ha z hz).1))
    have hs (z : Wire n) (hz : z ∈ A ∪ D) : 1 ≤ (U ∩ P.args z).card := by
      obtain ⟨_,x,hx,hu⟩ := ha _ hz
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hu,hx⟩⟩
    simpa using sum_le_sum hs
  have hc : U.card ≤ A.card + S.card := calc
    U.card ≤ (A ∪ R).card := card_le_card (by simp [A])
    _ ≤ A.card + R.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left card_image_le _
  rw [card_union_of_disjoint hd] at hl
  have hu (x : Wire n) (_ : x ∈ U) : P.degree x ≤ P.excess x + 1 := by
    unfold Net.excess
    omega
  have hm := sum_le_sum hu
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hm
  change D.card ≤ S.card + ∑ x ∈ U, P.excess x
  omega

variable [Fintype V]

theorem exits (ht : P.Used f) (hf : Reads G f)
    (hb : ∀ i ∈ T, i ∉ marked P ∧ ∃ j ∈ S, G.edge i j)
    (hd : ∀ i ∈ T, ∀ j ∈ S, ¬ Below G.edge i j) :
    T.card ≤ S.card + ∑ x ∈ region P S, P.excess x := by
  choose d h using fun i : ↥T => boundary ht hf (hb i i.property).1
  let D := univ.image d
  have hi : Function.Injective d := by
    intro i j he
    exact Subtype.ext ((h i).unique ht.toTrimmed hf (he.symm ▸ h j))
  have hc : D.card = T.card := by simp [D,card_image_of_injective _ hi]
  rw [← hc]
  apply exit_bound
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨hg,hn,_,_,x,y,_,ha,hy⟩ := h i
  refine ⟨hg,?_,y,by simp [ha],?_⟩
  · intro he
    obtain ⟨_,j,hj,hl⟩ := mem_region.mp he
    exact hd _ i.property _ hj (hn _ hl)
  obtain ⟨j,hj,he⟩ := (hb i i.property).2
  exact mem_region.mpr ⟨P.source hg (by simp [ha]),j,hj,hy j he⟩

theorem marked_outside (ht : P.Trimmed f) (hf : Reads G f) (hj : J ⊆ marked P)
    (hd : ∀ i ∈ J, ∀ j ∈ S, ¬ Below G.edge i j) :
    J.card ≤ ∑ x ∈ P.all \ region P S, P.excess x := by
  choose d h using fun i : ↥J => mem_marked.mp (hj i.property)
  let D := univ.image d
  have hi : Function.Injective d := by
    intro i j he
    exact Subtype.ext ((h i).2.unique ht hf (he.symm ▸ (h j).2))
  have hc : D.card = J.card := by simp [D,card_image_of_injective _ hi]
  have hw (x) (hx : x ∈ D) : x ∈ P.forks ∧ x ∉ region P S := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨(h i).1,?_⟩
    intro he
    obtain ⟨_,j,hj,hl⟩ := mem_region.mp he
    exact hd i i.property _ hj (corridor ht hf (h i).2.1.some hl)
  rw [← hc]
  apply le_trans _ (sum_le_sum_of_subset (f := P.excess)
    (show D ⊆ P.all \ region P S from fun x hx =>
      mem_sdiff.mpr ⟨(Net.mem_forks.mp (hw _ hx).1).1,(hw _ hx).2⟩))
  simpa using sum_le_sum (s := D) (fun x hx => Net.fork_excess (hw x hx).1)

/-- A certificate based on a selector set, its unmarked neighbors
and the marked vertices whose signals cannot enter its region. -/
theorem count (ht : P.Used f) (hf : Reads G f)
    (hb : ∀ i ∈ T, i ∉ marked P ∧ ∃ j ∈ S, G.edge i j) (hj : J ⊆ marked P)
    (hd : ∀ i, i ∈ T ∨ i ∈ J → ∀ j ∈ S, ¬ Below G.edge i j) :
    n + T.card + J.card ≤ P.gates.card + 1 + S.card := by
  have ha := exits ht hf hb (fun i hi => hd i (Or.inl hi))
  have hh := marked_outside ht.toTrimmed hf hj (fun i hi => hd i (Or.inr hi))
  have he := ht.budget
  have hs := sum_sdiff (show region P S ⊆ P.all from filter_subset _ _) (f := P.excess)
  rw [base_card] at he
  omega

end QGCT.Gap.PairTests
