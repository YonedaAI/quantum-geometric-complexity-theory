module

public import QGCT.Quantum.ConeChain

/-!
# A simultaneous obstruction to one-way boundary counting

Take n inputs and read positions 0 through n−1 and then 0 through
n−2 in a disjunction chain. Each raw variable directly feeds some
gate with full support. Consequently every feedback-free cut with a
nonempty query side transmits every input bit on the other side.
The circuit has 2n−2 gates, no dead gates, and computes disjunction.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone

variable {n m : ℕ} {C : Circuit signature n 1} {D : Finset (Fin n)}

/-- Every input has a direct reader whose cone contains all inputs. -/
def FullReaders (C : Circuit signature n 1) : Prop :=
  ∀ i, ∃ p : C.Slot, C.slotWire p = .input i ∧ inputs C (.gate p.1) = univ

lemma support_subset (K : DAGCut C D) (h0 : K.ports false = ∅)
    (w : Wire n C.size) (ho : K.owner w = true) : inputs C w ⊆ D := by
  cases w with
  | input i =>
    rw [inputs,singleton_subset_iff]
    exact of_decide_eq_true ho
  | gate g =>
    intro i hi
    rw [inputs] at hi
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    have hg : K.alice g = true := ho
    have h : K.owner ((C.program.lines g).wires a) = K.alice g := by
      by_contra hn
      have hp := K.port_of_read g a hn
      rw [hg,Bool.not_true,h0] at hp
      exact notMem_empty _ hp
    exact support_subset K h0 _ (h.trans hg) ha
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

theorem FullReaders.all_ports (hf : FullReaders C) (hd : D ≠ univ) (K : DAGCut C D)
    (h0 : K.ports false = ∅) (i : Fin n) (hi : i ∈ D) :
    Wire.input i ∈ K.ports true := by
  obtain ⟨p,hp,hu⟩ := hf i
  have hn : K.alice p.1 ≠ true := by
    intro h
    have hs := support_subset K h0 (.gate p.1) h
    rw [hu] at hs
    exact hd (Subset.antisymm (subset_univ _) hs)
  exact mem_filter.mpr ⟨mem_univ _,decide_eq_true hi,Or.inr ⟨p.1,hn,p.2,hp⟩⟩

theorem FullReaders.all_cuts (hf : FullReaders C) (hd : D ≠ univ) (K : DAGCut C D)
    (h0 : K.ports false = ∅) : D.card ≤ (K.ports true).card :=
  card_le_card_of_injOn Wire.input (fun i hi => hf.all_ports hd K h0 i hi)
    (fun _ _ _ _ he => Wire.input.inj he)

theorem FullReaders.all_boundaries (hf : FullReaders C) {Q : Finset (Fin n)} (hq : Q.Nonempty) :
    Qᶜ.card ≤ (boundary C Q).card := by
  have h : Qᶜ ⊆ (boundary C Q).biUnion (fun p => (univ.filter fun i =>
      C.slotWire p = .input i)) := by
    intro i hi
    obtain ⟨p,hp,hu⟩ := hf i
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,
      mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    · rw [hp,inputs,disjoint_singleton_left]
      exact mem_compl.mp hi
    · obtain ⟨j,hj⟩ := hq
      exact not_disjoint_iff.mpr ⟨j,hu.symm ▸ mem_univ j,hj⟩
  apply ((card_le_card h).trans card_biUnion_le).trans
  have h₁ (p : C.Slot) (_ : p ∈ boundary C Q) :
      (univ.filter fun i => C.slotWire p = .input i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact Wire.input.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  simpa using sum_le_sum h₁

def anyBit (n : ℕ) : BooleanFunction n := fun x => decide (∃ i, x i = true)

theorem chain_exists (hn : 2 ≤ n) :
    ∃ C : Circuit signature n 1, C.size = 2*n-2 ∧ C.NoDeadGates ∧
      C.Computes interpretation (single (anyBit n)) ∧ FullReaders C := by
  let u (t : ℕ) : Fin n := ⟨t%n,Nat.mod_lt _ (by omega)⟩
  have hu (i : Fin n) : u i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let k := 2*n-2
  let C := Chain.circuit u k
  refine ⟨C,rfl,Chain.no_dead _ _,?_,?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0]
    change (Chain.chain u k).trace interpretation x (Chain.lastWire u k) = anyBit n x
    apply Bool.eq_iff_iff.mpr
    rw [Chain.value,anyBit,decide_eq_true_eq]
    constructor
    · rintro ⟨s,_,hs⟩
      exact ⟨_,hs⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,by unfold k; omega,by rwa [hu]⟩
  intro i
  have ht : ∃ t, n-1 ≤ t ∧ t ≤ k ∧ u t = i := by
    by_cases h : i.val = n-1
    · exact ⟨i.val,by omega,by unfold k; omega,hu i⟩
    refine ⟨n+i.val,by omega,by unfold k; omega,Fin.ext ?_⟩
    exact (Nat.add_mod_left _ _).trans (Nat.mod_eq_of_lt i.isLt)
  obtain ⟨t,hlo,hhi,hti⟩ := ht
  obtain ⟨g,⟨a,ha⟩,hs⟩ := Chain.occurrence u (by omega : 1 ≤ t) hhi
  refine ⟨⟨g,a⟩,ha.trans (congrArg Wire.input hti),?_⟩
  rw [inputs_eq]
  apply eq_univ_of_forall
  intro j
  exact (hu j) ▸ hs j.val (by omega)

lemma anyBit_ne_hamiltonian (hm : 2 ≤ m) : anyBit (m*m) ≠ directedHamiltonian m := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let x : BitString (m*m) := fun i => decide (i = finProdFinEquiv (a,a))
  intro h
  have hx : directedHamiltonian m x = true := by
    rw [← h,anyBit,decide_eq_true_eq]
    exact ⟨finProdFinEquiv (a,a),by simp [x]⟩
  obtain ⟨ρ,_,hr⟩ := directedHamiltonian_iff.mp hx
  have he : b = a := (Prod.mk.inj (finProdFinEquiv.injective (of_decide_eq_true (hr b)))).1
  exact (by decide : 1 ≠ (0:ℕ)) (congrArg Fin.val he)

/-- Simultaneous satisfaction of all one-way port counts, even on
unbalanced cuts. The OR circuit fails the Hamiltonian predicate. -/
theorem one_way_obstruction (hm : 2 ≤ m) :
    ∃ C : Circuit signature (m*m) 1, C.size = 2*(m*m)-2 ∧ C.NoDeadGates ∧
      C.Computes interpretation (single (anyBit (m*m))) ∧
      ¬C.Computes interpretation (single (directedHamiltonian m)) ∧
      (∀ D : Finset (Fin (m*m)), D ≠ univ → ∀ K : DAGCut C D, K.ports false = ∅ →
        D.card ≤ (K.ports true).card) ∧
      ∀ Q : Finset (Fin (m*m)), Q.Nonempty → Qᶜ.card ≤ (boundary C Q).card := by
  obtain ⟨C,hsize,hn,hc,hf⟩ := chain_exists
    (show 2 ≤ m*m from hm.trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine ⟨C,hsize,hn,hc,?_,fun _ hd => hf.all_cuts hd,fun _ hq => hf.all_boundaries hq⟩
  intro hh
  apply anyBit_ne_hamiltonian hm
  funext x
  exact congrFun ((hc x).symm.trans (hh x)) 0

end QGCT.Quantum.Cone
