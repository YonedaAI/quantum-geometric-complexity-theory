module

public import QGCT.Quantum.GuardActivation

/-!
# Most surviving inputs have a single binary reader

Exclude candidates, variables with large guard expense and the
two-slot neighborhoods of thin, expensive and output gates.
A remaining variable has at most two readers and all reader guards
can be imposed at once.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

def special (k : ℕ) := insert D.out (D.thin ∪ D.heavy k)

def labels (k : ℕ) := D.active \ (D.candidates ∪ D.costly k ∪ D.near (D.special k))

lemma labels_card (k : ℕ) : D.active.card ≤ (D.labels k).card +
    4*D.remainder + 4*((D.heavy k).card + (D.costly k).card) + 4 := by
  have h := le_card_sdiff (D.candidates ∪ D.costly k ∪ D.near (D.special k)) D.active
  have hs : (D.special k).card ≤ D.thin.card + (D.heavy k).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have := card_union_le D.candidates (D.costly k)
  have := card_union_le (D.candidates ∪ D.costly k) (D.near (D.special k))
  have := D.near_card (D.special k)
  unfold labels remainder
  omega

lemma labels_sub (k : ℕ) : D.labels k ⊆ D.active := sdiff_subset

variable {i : Fin n} {g q : Fin C.size}

lemma label_expense (hi : i ∈ D.labels k) : D.expense (.input i) ≤ k := by
  by_contra! h
  have hm : i ∈ D.costly k := mem_filter.mpr ⟨D.labels_sub _ hi,h⟩
  exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_right _ hm))

open Classical in
lemma not_triple (hi : i ∈ D.labels k) {B : Finset (Fin C.size)}
    (h : D.Triple i B) : False :=
  (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨D.labels_sub _ hi,B,h⟩)))

lemma outside (hi : i ∈ D.labels k) : i ∉ D.near (D.special k) :=
  fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h)

lemma clean_gate (hl : g ∈ D.live) (h : g ∉ D.special k) :
    g ∈ D.binary ∧ D.weight g ≤ k ∧ g ≠ D.out := by
  simp only [special,mem_insert,mem_union,not_or] at h
  exact ⟨by_contra (fun he => h.2.1 (mem_sdiff.mpr ⟨hl,he⟩)),
    le_of_not_gt (fun he => h.2.2 (mem_filter.mpr ⟨hl,he⟩)),h.1⟩

lemma label_reader (hi : i ∈ D.labels k) (hg : g ∈ D.readers (.input i)) :
    g ∈ D.binary ∧ D.weight g ≤ k ∧ g ≠ D.out :=
  D.clean_gate (mem_filter.mp hg).1 (fun h => D.outside hi
    (D.near_direct h (mem_filter.mp hg).2))

lemma reader_cap (hi : i ∈ D.labels k) : (D.readers (.input i)).card ≤ 2 := by
  by_contra! h
  obtain ⟨g,hg,r,hr,q,hq,h₁,h₂,h₃⟩ := two_lt_card.mp h
  exact D.not_triple hi (B:={g,r,q}) ⟨g,(D.label_reader hi hg).1,r,(D.label_reader hi hr).1,
    q,(D.label_reader hi hq).1,h₁,h₂.symm,h₃.symm,
    (mem_filter.mp hg).2,(mem_filter.mp hr).2,Or.inl (mem_filter.mp hq).2,rfl⟩

def pins (i : Fin n) :=
  D.shield (.input i) ∪ (D.readers (.input i)).biUnion (fun g => D.shield (.gate g))

lemma pins_free (i : Fin n) : Disjoint (D.pins i) D.active := by
  refine disjoint_union_left.mpr ⟨D.shield_free _,disjoint_left.mpr ?_⟩
  intro p hp h
  obtain ⟨g,_,hg⟩ := mem_biUnion.mp hp
  exact disjoint_left.mp (D.shield_free _) hg h

lemma pins_card (hb : D.Bound P) (hi : i ∈ D.labels k) :
    (D.pins i).card ≤ 3*(k*P) := by
  rw [show 3*(k*P)=k*P+2*(k*P) by omega]
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (D.label_expense hi))) ?_)
  refine (Scope.Masking.Anchors.union_cost ?_).trans (Nat.mul_le_mul_right _ (D.reader_cap hi))
  intro g hg
  have h := (D.label_reader hi hg).2.1
  unfold weight at h
  exact (D.shield_card hb _).trans (Nat.mul_le_mul_right _ (by omega))

end QGCT.Quantum.Guard.Chart
