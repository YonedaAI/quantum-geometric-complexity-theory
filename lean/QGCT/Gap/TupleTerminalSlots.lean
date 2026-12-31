module

public import QGCT.Gap.TupleTerminal

/-!
# Retaining terminal wires while simulating an exchange

Augment every slot with the inputs and keep all previous
results across discards. Compare-exchange preserves the
total number of mandatory output occurrences exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


structure Above (S T : Pool n) : Prop where
  contains : S ⊆ T
  paid : inputs n ⊆ T

abbrev Carries (A B : Multiset (Pool n)) := Multiset.Rel Above A B

theorem one (h : Above S T) : Carries {S} {T} :=
  Multiset.Rel.cons h Multiset.Rel.zero

theorem unpack (h : Carries {S} A) : ∃ T, Above S T ∧ A = {T} := by
  change Multiset.Rel Above (S ::ₘ 0) A at h
  obtain ⟨T,B,ht,hb,rfl⟩ := Multiset.rel_cons_left.mp h
  rw [Multiset.rel_zero_left.mp hb]
  exact ⟨_,ht,rfl⟩

theorem start (n N : ℕ) : Carries (N • {(∅ : Pool n)}) (N • {inputs n}) := by
  induction N with
  | zero => simp [Carries]
  | succ N ih =>
    rw [succ_nsmul,succ_nsmul]
    exact ih.add (one ⟨Set.empty_subset _,Set.Subset.rfl⟩)

theorem trim (h : Carries A B) : Run (rules n) B A 0 := by
  induction h with
  | zero => exact .refl _
  | cons h _ ih =>
    simpa using (discard_run h.contains).add ih

theorem limit (E : Pool n) (h : Carries A B) :
    bill E B ≤ A.card * E.ncard := by
  induction h with
  | zero => simp [bill]
  | @cons S T A B h _ ih =>
    have hu : count E T ≤ E.ncard := Set.ncard_mono Set.inter_subset_left
    rw [Multiset.card_cons,Nat.succ_mul]
    change bill E ({T}+B) ≤ _
    rw [add,single]
    omega

theorem Above.both (h : Above S U) (g : Above T V) :
    Above (S ∪ T) (U ∪ V) ∧ Above (S ∩ T) (U ∩ V) :=
  ⟨⟨Set.union_subset_union h.contains g.contains,h.paid.trans Set.subset_union_left⟩,
    ⟨Set.inter_subset_inter h.contains g.contains,Set.subset_inter h.paid g.paid⟩⟩

theorem Above.more (x : BooleanFunction n) (h : Above S T) :
    Above (insert x S) (insert x T) :=
  ⟨Set.insert_subset_insert h.contains,h.paid.trans (Set.subset_insert _ _)⟩

def Simulates (E : Pool n) (u : Move (Pool n)) :=
  ∀ {A}, Carries u.take A → ∃ B c, Carries u.give B ∧ Run (rules n) A B c ∧
    c + bill E A ≤ (discount E u).cost + bill E B

theorem sim_seed (E : Pool n) : Simulates E (seed n) := by
  intro A h
  obtain ⟨T,ht,rfl⟩ := unpack h
  exact ⟨_,_,one ⟨ht.paid,ht.paid⟩,.refl _,Nat.add_le_add_right (Nat.zero_le _) _⟩

theorem sim_discard (E : Pool n) (h : T ⊆ S) : Simulates E (Batch.discard S T) := by
  intro A hh
  obtain ⟨V,hv,rfl⟩ := unpack hh
  exact ⟨_,_,one ⟨h.trans hv.contains,hv.paid⟩,.refl _,Nat.add_le_add_right (Nat.zero_le _) _⟩

theorem sim_exchange (E S T : Pool n) : Simulates E (exchange S T) := by
  intro A h
  obtain ⟨A₁,A₂,hu₁,hv₁,rfl⟩ := Multiset.rel_add_left.mp h
  obtain ⟨U,hu,rfl⟩ := unpack hu₁
  obtain ⟨V,hv,rfl⟩ := unpack hv₁
  obtain ⟨h₁,h₂⟩ := hu.both hv
  refine ⟨_,_,(one h₁).add (one h₂),exchange_run _ _,?_⟩
  rw [add,add,single,single,single,single,square]
  exact Nat.add_le_add_right (Nat.zero_le _) _

end Terminal

end QGCT.Gap.Tuple