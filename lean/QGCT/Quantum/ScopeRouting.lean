module

public import QGCT.Quantum.ScopeChanged

/-!
# Protection and routing of all surviving labels

Resilience preserves each active variable under arbitrary partial
substitution on the other ordinary leaves. When all its occurrences
are at one root, that root is a locally isolated signal.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {z : BitString n} {H : Finset (Fin n)} {i : Fin n} {t : Fin C.size}
    {f : BooleanFunction n}

theorem survives (hk : 2 ≤ k) (hc : C.Computes interpretation (single f))
    (hf : Resilient f A (scale k)) : Survives Z.roots Z.tree M.S Z.low := by
  intro H hH z i hi
  have hs := Z.active_sub hH hi
  have hd := Z.context_card hk (Z.active_degree hk hH hi)
  have hm := Z.retain_mask hc (hf.mono (scale_le k))
  obtain ⟨x,y,hx,hxy,he⟩ := hf i hs (Z.context i \ {i}) (by simp)
    ((card_le_card sdiff_subset).trans hd) (master M z)
  have hp : Z.Prepared {i} z x := by simpa [Prepared,Fixed] using hx
  have hvar : Varies x y {i} := fun _ h => hxy _ (by simpa using h)
  obtain ⟨t,_,_,j,hj,ht⟩ := Z.changed hm (singleton_subset_iff.mpr hi) hp hvar
    Z.out_root (out_changed M hc he)
  exact ⟨t,(mem_singleton.mp hj) ▸ ht⟩

def live (H : Finset (Fin n)) (z : BitString n) := residue Z.tree M.S H z

def nameSet (H : Finset (Fin n)) (z : BitString n) :=
  labels Z.roots (Z.live H z) (M.S ∪ H)

def route (H : Finset (Fin n)) (z : BitString n) (i : Fin n) : Fin C.size :=
  if h : i ∈ Z.nameSet H z then (card_eq_one.mp (mem_filter.mp h).2).choose else M.out

lemma route_eq (hi : i ∈ Z.nameSet H z) :
    owners Z.roots (Z.live H z) i = {Z.route H z i} := by
  rw [route,dite_eq_left hi]
  exact (card_eq_one.mp (mem_filter.mp hi).2).choose_spec

lemma routed : Routed Z.roots (Z.live H z) (Z.nameSet H z) (Z.route H z) := by
  intro i hi
  rw [Z.route_eq hi]
  exact mem_singleton_self _

def observe (g : Fin C.size) (x : BitString n) :=
  if g ∈ Z.roots then signal C g x else false

theorem local_readout (hm : M.read.marked ⊆ Z.retained)
    (hc : C.Computes interpretation (single f)) (H : Finset (Fin n)) (z : BitString n) :
    Readout f (Z.nameSet H z) (Z.route H z) Z.context (master M z) Z.observe := by
  constructor
  · intro i hi g hg x y hxy hx
    by_cases hr : g ∈ Z.roots
    · rw [observe,observe,ite_eq_left hr,ite_eq_left hr]
      by_contra he
      have hp : Z.Prepared {i} z x := by simpa [Prepared] using hx
      have hs : {i} ⊆ M.S ∪ H := singleton_subset_iff.mpr (mem_filter.mp hi).1
      obtain ⟨t,ht,_,j,hj,hw⟩ := Z.changed hm hs hp hxy hr he
      obtain rfl : j = i := mem_singleton.mp hj
      rw [← show Z.live H z = residue Z.tree M.S H z from rfl,Z.route_eq hi,mem_singleton] at hw
      exact (ht.trans_lt hg).ne hw
    simp [observe,hr]
  intro i hi j hj _ he x y hxy hx ho
  by_contra hne
  have hp : Z.Prepared {i,j} z x := by simpa [Prepared] using hx
  have hs : {i,j} ⊆ M.S ∪ H := insert_subset (mem_filter.mp hi).1
    (singleton_subset_iff.mpr (mem_filter.mp hj).1)
  obtain ⟨t,_,ht,l,hl,hw⟩ := Z.changed hm hs hp hxy Z.out_root (out_changed M hc hne)
  have hr := (mem_filter.mp (Z.routed _ hi)).1
  rw [observe,observe,ite_eq_left hr,ite_eq_left hr] at ho
  have he' : t = Z.route H z i := by
    change t ∈ owners Z.roots (Z.live H z) l at hw
    rcases mem_insert.mp hl with rfl | h
    · rwa [Z.route_eq hi,mem_singleton] at hw
    rw [mem_singleton] at h
    rw [h,Z.route_eq hj,mem_singleton,← he] at hw
    exact hw
  exact ht (he'.symm ▸ ho)

theorem route_ties (hi : i ∈ Z.nameSet H z) :
    (ties (Z.nameSet H z) (Z.route H z) i).card ≤ 4*k+2 := by
  let D := ties (Z.nameSet H z) (Z.route H z) i
  let t := Z.route H z i
  have ht := (mem_filter.mp (Z.routed _ hi)).1
  calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ j ∈ D, (Z.live H z t).hits j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hl,he⟩ := mem_filter.mp hj
      rw [show t = Z.route H z j from he.symm]
      exact (mem_filter.mp (Z.routed _ hl)).2
    _ ≤ ∑ j, (Z.live H z t).hits j := sum_le_sum_of_subset (subset_univ _)
    _ = (Z.live H z t).tally (weight univ) := (Term.tally_weight _ _).symm
    _ ≤ _ := (Term.tally_replace _ _ _).trans (Z.tree_size ht)

end QGCT.Quantum.Scope.Masking.Anchors
