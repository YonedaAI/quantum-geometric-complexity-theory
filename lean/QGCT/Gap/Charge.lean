module

public import QGCT.Gap.Witness

/-!
# Witness counts under free moves and paid gates
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n c : ℕ} {T U : Triple n} {S R : Pool n} {x : BooleanFunction n} {F : Family n}

def Present (T : Triple n) (S : Pool n) : Prop := ∃ x ∈ S, Witnesses T x
def hits (T : Triple n) (A : Config n) := A.countP (Present T)

theorem Present.mono (h : Present T S) (hs : S ⊆ R) : Present T R := by
  obtain ⟨x,hx,hw⟩ := h
  exact ⟨x, hs hx, hw⟩

theorem present_union : Present T (S ∪ R) ↔ Present T S ∨ Present T R := by
  simp only [Present, Set.mem_union]
  grind

theorem present_insert : Present T (insert x S) ↔ Witnesses T x ∨ Present T S := by
  simp only [Present, Set.mem_insert_iff]
  grind

@[simp] theorem hits_add (T : Triple n) (A B : Config n) :
    hits T (A + B) = hits T A + hits T B := Multiset.countP_add _ _ _

@[simp] theorem hits_one (T : Triple n) (S : Pool n) :
    hits T {S} = if Present T S then 1 else 0 := by
  change hits T (S ::ₘ 0) = _
  rw [hits,Multiset.countP_cons]
  simp

@[simp] theorem hits_many (T : Triple n) (A : Config n) (k : ℕ) :
    hits T (k • A) = k * hits T A := Multiset.countP_nsmul _ _ _

theorem hits_empty (T : Triple n) : hits T {∅} = 0 := by simp [Present]

theorem hits_inputs (T : Triple n) : hits T {inputs n} = 0 := by
  have hu : ¬ Present T (inputs n) := by
    rintro ⟨x,hx,hw⟩
    exact no_input_witness T hx hw
  simp [hu]

theorem hits_outputs (h : T ∈ F) : hits T {outputs F} = 1 := by
  have hu : Present T (outputs F) := ⟨_,mem_outputs h,target_witnesses T⟩
  simp [hu]

theorem hits_discard (T : Triple n) (hs : S ⊆ R) : hits T {S} ≤ hits T {R} := by
  simp only [hits_one]
  split_ifs with h h' <;> first | decide | exact (h' (h.mono hs)).elim

theorem hits_swap (T : Triple n) (S R : Pool n) :
    hits T ({S ∪ R}+{S ∩ R}) ≤ hits T ({S}+{R}) := by
  have hi : Present T (S ∩ R) → Present T S ∧ Present T R :=
    fun h => ⟨h.mono Set.inter_subset_left,h.mono Set.inter_subset_right⟩
  simp only [hits_add,hits_one,present_union]
  split_ifs <;> grind

theorem total_swap (F : Family n) (S R : Pool n) :
    total F ({S ∪ R}+{S ∩ R}) = total F ({S}+{R}) :=
  sum_congr rfl fun _ _ => occ_swap S R _

theorem total_inputs (F : Family n) : total F {inputs n} = 0 := by
  simp [total,target_not_input]

theorem total_discard (F : Family n) (hs : S ⊆ R) : total F {S} ≤ total F {R} := by
  apply sum_le_sum
  intro T _
  simp only [occ_one]
  split_ifs with h h' <;> first | decide | exact (h' (hs h)).elim

theorem total_insert (S : Pool n) (hu : U ∈ F) :
    total F {insert (target U) S} ≤ total F {S} + 1 := by
  have hi (T) : occ {insert (target U) S} (target T) ≤ occ {S} (target T) +
      if T = U then 1 else 0 := by
    simp only [occ_one,Set.mem_insert_iff,target_injective.eq_iff]
    split_ifs <;> grind
  simpa [total,sum_add_distrib,hu] using sum_le_sum (s := F) (fun T _ => hi T)

theorem total_other (S : Pool n) (h : ¬∃ T ∈ F, target T = x) :
    total F {insert x S} = total F {S} := by
  apply sum_congr rfl
  intro T ht
  have hu : target T ≠ x := fun he => h ⟨T,ht,he⟩
  simp [hu]

@[simp] theorem multiplicity_zero (T : Triple n) : multiplicity T 0 = 0 := by
  simp [multiplicity]

@[simp] theorem multiplicity_add (T : Triple n) (u v : Pairs n) :
    multiplicity T (u+v) = multiplicity T u + multiplicity T v := Multiset.countP_add _ _ _

@[simp] theorem multiplicity_one (T : Triple n) (D : Pair n) :
    multiplicity T {D} = if Hit T D then 1 else 0 := by
  change multiplicity T (D ::ₘ 0) = _
  rw [multiplicity,Multiset.countP_cons]
  simp

@[simp] theorem multiplicity_many (T : Triple n) (u : Pairs n) (k : ℕ) :
    multiplicity T (k • u) = k * multiplicity T u := Multiset.countP_nsmul _ _ _

/-- Every unit of cost pays either for a new target or for at most one
pair occurrence. The pairs must cover every net increase in witness count. -/
def Charge (F : Family n) (A B : Config n) (c : ℕ) (u : Pairs n) : Prop :=
  u.card + total F B ≤ total F A + c ∧
    ∀ T ∈ F, hits T B ≤ hits T A + multiplicity T u

theorem charge_aux (x : BooleanFunction n) :
    ∃ u : Pairs n, u.card ≤ 1 ∧ ∀ T, Witnesses T x → 1 ≤ multiplicity T u := by
  by_cases h : ∃ T, Witnesses T x
  · obtain ⟨_,ht⟩ := h
    obtain ⟨D,hd⟩ := common_pair ht
    exact ⟨{D},by simp,fun T ht => by simp [hd T ht]⟩
  exact ⟨0,by simp,fun T ht => (h ⟨T,ht⟩).elim⟩

theorem charge_gate (F : Family n) (S : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    ∃ u, Charge F {S} {insert (applyGate o v) S} 1 u := by
  by_cases h : ∃ U ∈ F, target U = applyGate o v
  · obtain ⟨U,hu,he⟩ := h
    rw [← he]
    refine ⟨0,by simpa using total_insert S hu,fun T _ => ?_⟩
    obtain ⟨i,hi⟩ := producer_witness o v he.symm
    have ha : Witnesses T (target U) → Present T S := by
      intro ht
      rw [target_unique ht]
      exact ⟨_,hv i,hi⟩
    simp only [hits_one,present_insert,multiplicity_zero]
    split_ifs <;> grind
  obtain ⟨u,hc,hm⟩ := charge_aux (applyGate o v)
  refine ⟨u,?_,fun T _ => ?_⟩
  · rw [total_other S h]
    omega
  have ht := hm T
  simp only [hits_one,present_insert]
  split_ifs <;> grind

end QGCT.Gap.Cover
