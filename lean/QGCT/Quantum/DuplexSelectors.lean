module

public import QGCT.Quantum.DuplexChain
public import QGCT.Quantum.DAGAmbiguity

/-!
# Conditional information for sparse Hamiltonian query inputs

Keep a fixed data table under every address and vary only selector
coordinates. Even after arbitrary additional coordinates transfer to
Bob, his query word has at most 12m possible nonzero positions.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone.Duplex

variable {m : ℕ} (ρ : Perm (Fin m)) (Z : Finset (Fin (m*m)))

def marked := pull ρ (controls m) ∪ Z

def table := (marked ρ Z)ᶜ ∩ pull ρ (forward m 0)

abbrev Row := ↥(table ρ Z) → Bool

def data (d : Row ρ Z) : BitString (m*m) :=
  fun i => if h : i ∈ table ρ Z then d ⟨i,h⟩ else false

lemma table_size : (forward m 0).card ≤ (table ρ Z).card + Z.card := by
  have hs : pull ρ (forward m 0) \ Z ⊆ table ρ Z := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨mem_compl.mpr (notMem_union.mpr ⟨fun h =>
      disjoint_left.mp (controls_disjoint m) (mem_pull.mp hi) (mem_pull.mp h),hn⟩),hi⟩
  have := le_card_sdiff Z (pull ρ (forward m 0))
  rw [card_pull] at this
  have h := card_le_card hs
  omega

structure Selectors where
  query : ↥(table ρ Z) → BitString (m*m)
  sparse : ∀ j i, i ∉ pull ρ (controls m) → query j i = false
  reads : ∀ d j, directedHamiltonian m (mix (marked ρ Z)ᶜ (data ρ Z d) (query j)) = d j
  filled : ∀ d j, anyBit (m*m) (mix (marked ρ Z)ᶜ (data ρ Z d) (query j)) = true

theorem selectors_exist (hm : 4 < m) : Nonempty (Selectors ρ Z) := by
  let e := relabel ρ
  choose q hq h using fun j : ↥(table ρ Z) =>
    forward_selector hm (mem_pull.mp (mem_inter.mp j.property).2)
  let y (j : ↥(table ρ Z)) := q j ∘ e
  let u (d : Row ρ Z) (j : ↥(table ρ Z)) := mix (marked ρ Z)ᶜ (data ρ Z d) (y j)
  have hu (d) (j) :
      mix (forward m 0) (u d j ∘ e.symm) (q j) = u d j ∘ e.symm := by
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    by_cases ht : e k ∈ forward m 0
    · simp [mix,ht]
    by_cases hk : k ∈ (marked ρ Z)ᶜ
    · have ha : k ∉ table ρ Z := fun h => ht (mem_pull.mp (mem_inter.mp h).2)
      have hz := hq j (e k) fun hc => mem_compl.mp hk (mem_union_left _ (mem_pull.mpr hc))
      simp [u,mix,ht,hk,data,ha,hz]
    simp [u,mix,y,ht,hk]
  refine ⟨⟨y,fun j i hi => hq j _ fun hi' => hi (mem_pull.mpr hi'),?_,?_⟩⟩
  · intro d j
    have hv := h j (u d j ∘ e.symm)
    rw [hu,invariant ρ] at hv
    exact hv.trans (by simp [u,mix,data,j.property,(mem_inter.mp j.property).1,e])
  intro d j
  have hs := selector_saturates hm (h j) (u d j ∘ e.symm)
  rw [hu,anyBit,decide_eq_true_eq] at hs
  obtain ⟨i,hi⟩ := hs
  exact decide_eq_true (show ∃ k, u d j k = true from ⟨e.symm i,hi⟩)

variable {ρ Z} {C : Circuit signature (m*m) 1}

theorem sparse_entropy (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (Y : Selectors ρ Z) :
    (table ρ Z).card*2^(table ρ Z).card ≤
      2*∑ d, ((split C (marked ρ Z)).ambiguous interpretation (data ρ Z) Y.query d).card := by
  simpa only [Fintype.card_coe,pow_one] using
    (split C (marked ρ Z)).ambiguity_entropy interpretation (data ρ Z) Y.query hc Y.reads
      (b := 1) (fun w _ => unary C _ w)

/-- The predictor can use all prior visible traces on every query at
once. Only errors witnessed on these actual selector instances count. -/
theorem sparse_prediction (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (Y : Selectors ρ Z) (P : (split C (marked ρ Z)).Forecast ↥(table ρ Z))
    {r t : ℕ} (hr : 8*r ≤ 2^t) :
    r*(table ρ Z).card*2^(table ρ Z).card ≤
      ((split C (marked ρ Z)).ports true).card*2^(table ρ Z).card +
      r*t*∑ d, ((split C (marked ρ Z)).errors interpretation (data ρ Z d) Y.query P).card := by
  simpa only [Fintype.card_coe] using (split C (marked ρ Z)).forecast_entropy hc
    (data ρ Z) Y.query Y.reads P (b := 1) (r := r) (t := t)
    (fun w _ => unary C _ w) (by norm_num; omega)

end QGCT.Quantum.Cone.Duplex
