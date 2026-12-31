module

public import QGCT.Batch.Operational
public import Mathlib.Data.Set.Card

/-!
# Derivations from a common context

A support is a set of allowed gate outputs. A function follows from a
context if every pool containing the context and inputs and closed under
the supported gates contains the function. This least-closure formulation
counts shared outputs only once. It is equivalent to actual one-pool
execution, even when the support contains cycles or redundant outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d c : ℕ} {S T W U : Pool n} {f : BooleanFunction n}

def ClosedUnder (W U : Pool n) : Prop :=
  ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
    applyGate o v ∈ W → (∀ i, v i ∈ U) → applyGate o v ∈ U

def Derives (S W : Pool n) (f : BooleanFunction n) : Prop :=
  ∀ U, inputs n ⊆ U → S ⊆ U → ClosedUnder W U → f ∈ U

/-- At most `d` distinct gate outputs are needed with the context `S` free. -/
def CheapFrom (S : Pool n) (f : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ W : Pool n, W.ncard ≤ d ∧ Derives S W f

namespace Derives

theorem input (h : f ∈ inputs n) : Derives S W f := fun _ hi _ _ => hi h

theorem given (h : f ∈ S) : Derives S W f := fun _ _ hs _ => hs h

theorem mono (h : Derives S W f) (hw : W ⊆ U) : Derives S U f :=
  fun _ hi hs hu => h _ hi hs (fun o v hv => hu o v (hw hv))

theorem context (h : Derives S W f) (hs : S ⊆ T) : Derives T W f :=
  fun _ hi ht hu => h _ hi (hs.trans ht) hu

theorem substitute (h : Derives S W f) (hw : W ⊆ U) (hs : ∀ g ∈ S, Derives T U g) :
    Derives T U f := by
  intro B hi ht hu
  exact (h.mono hw) B hi (fun g hg => hs g hg B hi ht hu) hu

theorem gate (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hw : applyGate o v ∈ W) (hv : ∀ i, Derives S W (v i)) : Derives S W (applyGate o v) :=
  fun B hi hs hu => hu o v hw (fun i => hv i B hi hs hu)

/-- Repeatedly add a newly enabled output. The measure is the number of
still missing support entries, so cyclic supports cause no problem. -/
theorem run_from {U : Pool n} (h : Derives S W f) (hi : inputs n ⊆ U) (hs : S ⊆ U) :
    ∃ c, c ≤ (W \ U).ncard ∧ Run (rules n) {U} {{f}} c := by
  by_cases hf : f ∈ U
  · exact ⟨0, Nat.zero_le _, discard_run (Set.singleton_subset_iff.mpr hf)⟩
  have hc : ¬ ClosedUnder W U := fun hu => hf (h _ hi hs hu)
  unfold ClosedUnder at hc
  push Not at hc
  obtain ⟨o, v, hw, hv, hn⟩ := hc
  let V := insert (applyGate o v) U
  have hu : U ⊆ V := Set.subset_insert _ _
  have hd : (W \ V).ncard < (W \ U).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (Set.sdiff_subset_sdiff_right hu)).mpr
      ⟨applyGate o v, ⟨hw, hn⟩, fun hx => hx.2 (Set.mem_insert _ _)⟩)
  obtain ⟨c, hl, hr⟩ := run_from h (hi.trans hu) (hs.trans hu)
  exact ⟨1+c, by omega, (gate_run U o v hv).trans hr⟩
termination_by (W \ U).ncard

theorem poolCost_le (h : Derives ∅ W f) : poolCost {f} ≤ W.ncard := by
  obtain ⟨c, hc, hu⟩ := h.run_from (U := inputs n) Set.Subset.rfl (Set.empty_subset _)
  have hr : Run (rules n) (1 • {∅}) (1 • {{f}}) c := by
    rw [one_nsmul, one_nsmul]
    simpa only [zero_add] using (seed_run n).trans hu
  rw [← batchCost_one]
  exact (batchCost_le (produces_iff.mpr hr)).trans (hc.trans (Set.ncard_le_ncard Set.sdiff_subset))

end Derives

def Supported (S W : Pool n) (A : Multiset (Pool n)) : Prop :=
  ∀ U ∈ A, ∀ f ∈ U, Derives S W f

@[simp] theorem supported_singleton : Supported S W {U} ↔ ∀ f ∈ U, Derives S W f := by
  simp [Supported]

@[simp] theorem supported_add {A B : Multiset (Pool n)} :
    Supported S W (A + B) ↔ Supported S W A ∧ Supported S W B := by
  simp only [Supported, Multiset.mem_add]
  grind

theorem Supported.mono {A : Multiset (Pool n)} (h : Supported S W A) (hw : W ⊆ U) :
    Supported S U A := fun T ht g hg => (h T ht g hg).mono hw

theorem supported_move {m : Move (Pool n)} (hm : m ∈ rules n) (h : Supported S W m.take) :
    ∃ U : Pool n, W ⊆ U ∧ U.ncard ≤ W.ncard + m.cost ∧ Supported S U m.give := by
  rcases (mem_rules _).mp hm with rfl | ⟨A, B, ht, rfl⟩ | ⟨A, B, rfl⟩ | ⟨A, o, v, hv, rfl⟩
  · exact ⟨W, Set.Subset.rfl, le_rfl, supported_singleton.mpr fun _ hf => Derives.input hf⟩
  · exact ⟨W, Set.Subset.rfl, le_rfl, supported_singleton.mpr fun _ hf =>
      supported_singleton.mp h _ (ht hf)⟩
  · simp only [exchange, supported_add, supported_singleton] at h ⊢
    refine ⟨W, Set.Subset.rfl, le_rfl, ?_, fun g hg => h.1 g hg.1⟩
    rintro g (hg | hg)
    · exact h.1 g hg
    · exact h.2 g hg
  · simp only [Batch.gate, supported_singleton] at h ⊢
    have ih : W ⊆ insert (applyGate o v) W := Set.subset_insert _ _
    refine ⟨_, ih, Set.ncard_insert_le _ _, fun g hg => ?_⟩
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact Derives.gate o v (Set.mem_insert _ _) (fun j => (h _ (hv j)).mono ih)
    · exact (h _ hg).mono ih

/-- One global support of at most the number of paid gates suffices for
all terminal pools, regardless of how they exchanged information. -/
theorem Run.support {A B : Multiset (Pool n)} (h : Run (rules n) A B c)
    (hs : Supported S W A) :
    ∃ U : Pool n, U.ncard ≤ W.ncard + c ∧ Supported S U B := by
  induction h generalizing W with
  | refl => exact ⟨W, le_rfl, hs⟩
  | cons m hm Z _ ih =>
    obtain ⟨ht, hz⟩ := supported_add.mp hs
    obtain ⟨V, hv, hc, hu⟩ := supported_move hm ht
    obtain ⟨D, hd, he⟩ := ih (supported_add.mpr ⟨hu, hz.mono hv⟩)
    exact ⟨D, by omega, he⟩

theorem cheapFrom_iff :
    CheapFrom S f d ↔ ∃ c, c ≤ d ∧ Run (rules n) {S ∪ inputs n} {{f}} c := by
  constructor
  · rintro ⟨W, hw, h⟩
    obtain ⟨c, hc, hu⟩ := h.run_from Set.subset_union_right Set.subset_union_left
    exact ⟨c, hc.trans ((Set.ncard_le_ncard Set.sdiff_subset).trans hw), hu⟩
  · rintro ⟨c, hc, hu⟩
    have hs : Supported S ∅ {S ∪ inputs n} := by
      apply supported_singleton.mpr
      rintro x (hx | hx)
      · exact Derives.given hx
      · exact Derives.input hx
    obtain ⟨U, ht, he⟩ := hu.support hs
    rw [Set.ncard_empty, zero_add] at ht
    exact ⟨U, ht.trans hc, supported_singleton.mp he f rfl⟩

theorem Derives.univ (f : BooleanFunction n) : Derives ∅ Set.univ f := by
  have hs : Supported ∅ ∅ ({∅} : Multiset (Pool n)) := by simp
  obtain ⟨U, _, he⟩ := (pool_run {f}).support hs
  exact (supported_singleton.mp he f rfl).mono (Set.subset_univ _)

end QGCT.Batch
