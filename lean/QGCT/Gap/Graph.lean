module

public import QGCT.Gap.Fractional

/-!
# Triple disjunctions sharing one projection

An edge requests the disjunction of its endpoints with projection zero.
Every integer pair multicover can be replaced at equal cost by helpers
joining projection zero to one vertex. This is precisely vertex multicover.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Graph (n : ℕ) := Finset (Pair n)

variable {n N : ℕ} {G : Graph n} {a : Fin n → ℕ} {u : Pairs (n+1)}

def extend (D : Pair n) : Triple (n+1) :=
  ⟨insert 0 (D.val.map (Fin.succEmb n)),by
    have h : (0 : Fin (n+1)) ∉ D.val.map (Fin.succEmb n) := by simp
    rw [card_insert_of_notMem h,card_map,D.property]⟩

@[simp] theorem mem_extend (D : Pair n) (i : Fin n) : i.succ ∈ (extend D).val ↔ i ∈ D.val := by
  simp [extend]

theorem extend_injective : Function.Injective (extend (n := n)) := by
  intro D E he
  apply Subtype.ext
  ext i
  rw [← mem_extend,← mem_extend,he]

def triples (G : Graph n) : Family (n+1) := G.image extend

@[simp] theorem triples_card (G : Graph n) : (triples G).card = G.card :=
  card_image_of_injective _ extend_injective

def edgePool (G : Graph n) := outputs (triples G)

def VertexCover (G : Graph n) (N : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ D ∈ G, N ≤ ∑ i ∈ D.val, a i

def star (i : Fin n) : Pair (n+1) :=
  ⟨{0,i.succ}, by simp [Ne.symm (Fin.succ_ne_zero i)]⟩

@[simp] theorem star_hit (D : Pair n) (i : Fin n) :
    Hit (extend D) (star i) ↔ i ∈ D.val := by
  change {0,i.succ} ⊆ (extend D).val ↔ _
  rw [insert_subset_iff,singleton_subset_iff,mem_extend]
  exact and_iff_right (mem_insert_self _ _)

def stars (a : Fin n → ℕ) : Pairs (n+1) := ∑ i, a i • ({star i} : Pairs (n+1))

@[simp] theorem stars_card (a : Fin n → ℕ) : (stars a).card = ∑ i, a i := by
  simp [stars,Multiset.card_sum]

theorem stars_hits (D : Pair n) (a : Fin n → ℕ) :
    multiplicity (extend D) (stars a) = ∑ i ∈ D.val, a i := by
  change Multiset.countPAddMonoidHom (Hit (extend D)) (∑ i, a i • ({star i} : Pairs (n+1))) = _
  rw [map_sum]
  change (∑ i, multiplicity (extend D) (a i • ({star i} : Pairs (n+1)))) = _
  simp [mul_ite,sum_ite_mem]

theorem VertexCover.covers (ha : VertexCover G N a) : Covers (triples G) N (stars a) := by
  intro T ht
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ht
  rw [stars_hits]
  exact ha D hd

theorem VertexCover.upper (ha : VertexCover G N a) :
    integerCost (triples G) N ≤ ∑ i, a i := by
  simpa using ha.covers.integer_upper

theorem pair_vertex (P : Pair (n+1)) : ∃ i : Fin n, i.succ ∈ P.val := by
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset (Fin (n+1))).card < P.val.card by
      rw [card_singleton,P.property]; decide)
  cases i using Fin.cases with
  | zero => exact (hne (mem_singleton_self _)).elim
  | succ j => exact ⟨j,hi⟩

theorem replace_pairs (u : Pairs (n+1)) :
    ∃ a : Fin n → ℕ, (∑ i, a i) = u.card ∧
      ∀ D : Pair n, multiplicity (extend D) u ≤ ∑ i ∈ D.val, a i := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons P u ih =>
    obtain ⟨a,he,ha⟩ := ih
    obtain ⟨j,hj⟩ := pair_vertex P
    refine ⟨fun i => a i + if i = j then 1 else 0,?_,fun D => ?_⟩
    · simp [sum_add_distrib,he]
    rw [← Multiset.singleton_add,multiplicity_add,multiplicity_one,sum_add_distrib,
      sum_ite_eq' D.val j (fun _ => 1)]
    have hd := ha D
    by_cases hp : Hit (extend D) P
    · have hm : j ∈ D.val := (mem_extend D j).mp (hp hj)
      rw [ite_eq_left hp,ite_eq_left hm]
      omega
    rw [ite_eq_right hp]
    omega

theorem Covers.vertex (hu : Covers (triples G) N u) :
    ∃ a, VertexCover G N a ∧ (∑ i, a i) = u.card := by
  obtain ⟨a,he,ha⟩ := replace_pairs u
  exact ⟨a, fun D hd => (hu _ (mem_image_of_mem _ hd)).trans (ha D),he⟩

theorem vertex_attained (G : Graph n) (N : ℕ) :
    ∃ a, VertexCover G N a ∧ (∑ i, a i) = integerCost (triples G) N := by
  obtain ⟨u,hu,he⟩ := integer_attained (triples G) N
  obtain ⟨a,ha,h⟩ := hu.vertex
  exact ⟨a,ha,h.trans he⟩

theorem vertex_exact (G : Graph n) (N : ℕ) :
    IsLeast {k | ∃ a, VertexCover G N a ∧ (∑ i, a i) = k} (integerCost (triples G) N) := by
  refine ⟨vertex_attained G N,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ha.upper

end QGCT.Gap.Cover
