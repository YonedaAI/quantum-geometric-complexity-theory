module

public import QGCT.Quantum.LocalizeRatio

/-!
# Accounting for all fixed wires outside the packing

A gate whose value is fixed by the pins of any gain has an individual
certificate. All such gates outside the original paid sets can be
added to the same charge, regardless of their multiplicity.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

variable {n m d : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}

open Classical in
def locked (A : Finset (Gain C E)) :=
  univ.filter (fun g => ∃ p ∈ A, ∃ c, Fixed C p.i p.j p.b (.gate g) c)

@[simp] lemma mem_locked :
    g ∈ locked A ↔ ∃ p ∈ A, ∃ c, Fixed C p.i p.j p.b (.gate g) c := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

def covered (A : Finset (Gain C E)) := spent A ∪ locked A

def extra (A : Finset (Gain C E)) := covered A \ spent A

lemma spent_sub (A : Finset (Gain C E)) : spent A ⊆ covered A := subset_union_left

lemma covered_count (A : Finset (Gain C E)) :
    (extra A).card + (spent A).card = (covered A).card :=
  card_sdiff_add_card_eq_card (spent_sub _)

open QGCT.Quantum.Guard

lemma certified (M : Assignment A) (hg : g ∈ covered A) :
    Simple M.circuit M.z (used A) (addr g 11) := by
  rcases mem_union.mp hg with hg | hg
  · exact M.main_simple hg
  cases ht : M.pulse M.z g with
  | true =>
    refine ⟨_,M.localPins_sub g,M.localPins_size g,Or.inl ⟨traceAt C M.z (.gate g),?_⟩⟩
    intro x h
    exact M.activated_main ((M.pulse_eq h).trans ht)
  | false =>
    obtain ⟨p,hp,b,hb⟩ := mem_locked.mp hg
    obtain ⟨hi,hj⟩ := M.agree p hp
    refine ⟨p.labels,subset_biUnion_of_mem Gain.labels hp,p.label_count.trans (by decide),
      Or.inl ⟨b,?_⟩⟩
    intro x h
    exact (M.value_lift x (.gate g)).trans ((M.inactive_trace ht x).1.trans
      (hb x ((h _ (by simp [Gain.labels])).trans hi) ((h _ (by simp [Gain.labels])).trans hj)))

def leftovers (A : Finset (Gain C E)) :=
  (univ.filter fun g => signature.Arity (C.program.lines g).op < 2) \ covered A

lemma original_op (M : Assignment A) (g : Fin C.size) :
    (M.circuit.program.lines (addr g 11)).op = (C.program.lines g).op := by
  change (M.program.lines _).op = _
  rw [M.program_block]
  change (M.synth g).op = _
  unfold Assignment.synth
  split <;> rfl

theorem chart_tight (M : Assignment A) (h : Pack A)
    (o : Fin C.size) (ho : C.outputs 0 = .gate o) :
    ∃ D : Chart M.circuit E, D.Bound 6 ∧ D.binary.card + 3*E.card + A.card +
      (extra A).card + (leftovers A).card ≤ C.size + 3*D.active.card := by
  have he : M.circuit.outputs 0 = .gate (addr o 11) := by
    change lift (C.outputs 0) = _
    rw [ho];rfl
  let H := (covered A)ᶜ.image fun g => addr g 11
  have hs (t) (ht : t ∉ H) : Simple M.circuit M.z (used A) t := by
    by_cases hb : t ∈ Assignment.untouched (A:=A)
    · obtain ⟨g,_,rfl⟩ := mem_image.mp hb
      exact certified M (Classical.byContradiction fun hg =>
        ht (mem_image_of_mem (fun g => addr g 11) (mem_compl.mpr hg)))
    exact M.all_simple t hb
  obtain ⟨D,hd,ha,hb⟩ := to_chart_tight (C:=M.circuit) hs _ he E
  have hu : used A ⊆ E := biUnion_subset.mpr fun p _ => p.label_sub
  let B := covered A ∪ leftovers A
  have hs' : D.binary ⊆ Bᶜ.image (fun g => addr g 11) := by
    intro t ht
    obtain ⟨h',hbin⟩ := hb t ht
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h'
    refine mem_image_of_mem _ (mem_compl.mpr (notMem_union.mpr ⟨mem_compl.mp hg,?_⟩))
    intro h
    unfold Binary at hbin
    rw [original_op] at hbin
    exact not_lt_of_ge hbin (mem_filter.mp (mem_sdiff.mp h).1).2
  have hc : D.binary.card ≤ Bᶜ.card := (card_le_card hs').trans card_image_le
  have hh := card_add_card_compl B
  have ht : B.card = (covered A).card+(leftovers A).card :=
    card_union_of_disjoint sdiff_disjoint.symm
  rw [Fintype.card_fin] at hh
  have := h.bounds
  have := covered_count A
  have := card_sdiff_add_card_eq_card hu
  exact ⟨D,hd,by rw [ha];omega⟩

theorem chart (M : Assignment A) (h : Pack A)
    (o : Fin C.size) (ho : C.outputs 0 = .gate o) :
    ∃ D : Chart M.circuit E, D.Bound 6 ∧ D.binary.card + 3*E.card + A.card +
      (extra A).card ≤ C.size + 3*D.active.card := by
  obtain ⟨D,hD,ht⟩ := chart_tight M h o ho
  exact ⟨D,hD,le_trans (Nat.le_add_right _ _) ht⟩

end QGCT.Quantum.Frontier
