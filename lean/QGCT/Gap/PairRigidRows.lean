module

public import QGCT.Gap.PairRigidFirst

/-!
# Small rows detecting a hidden input

For every selector i and nonselector j there are two
backgrounds differing only at j. Raising i changes the
answer on both. Raising another selector instead makes
the answer distinguish the backgrounds.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {e : I × Vertex ≃ Fin n} {D : BitString n → Prop}
  {P : Scheme D} {x y z : Wire n} {i j : Fin n}

theorem selector_status (v : Vertex) :
    (∃ i : Slot, 3 ≤ i.val ∧ i.castSucc = v) ↔ v ∈ selectors := by
  revert v
  decide

theorem select_at (e : I × Vertex ≃ Fin n) (k : I) (v : Vertex) :
    Select e (e (k,v)) ↔ v ∈ selectors := by
  rw [← selector_status]
  constructor
  · rintro ⟨⟨b,j⟩,hj,he⟩
    exact ⟨j,hj,congrArg (fun p : I × Vertex => p.2) (e.injective he)⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨(k,j),hj,rfl⟩

theorem selector_neighbors :
    ∀ i j : Vertex, i ∈ selectors → j ∉ selectors →
      ∃ a l, l ∈ selectors ∧ Edge a i ∧ ¬ Edge a j ∧ ¬ Edge a l ∧ Edge j l := by decide

theorem center_edge : ∀ i ∈ selectors, Edge 6 i := by decide

theorem neighboring (e : I × Vertex ≃ Fin n) (hi : Select e i) (hj : ¬ Select e j) :
    ∃ a l, Select e l ∧ readout e (line a i) = true ∧ readout e (line a j) = false ∧
      readout e (line a l) = false ∧ readout e (line j l) = true := by
  obtain ⟨⟨u,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨v,j⟩,rfl⟩ := e.surjective j
  rw [select_at] at hi hj
  obtain ⟨a,l,hl,ha,hb,hc,hd⟩ := selector_neighbors i j hi hj
  have he (u v : I) (i j : Vertex) :
      readout e (line (e (u,i)) (e (v,j))) = true ↔ u = v ∧ Edge i j :=
    (combined_reads _).pair _ _
  by_cases hu : u = v
  · subst v
    exact ⟨e (u,a),e (u,l),(select_at _ _ _).mpr hl,(he _ _ _ _).mpr ⟨rfl,ha⟩,
      Bool.eq_false_iff.mpr (fun h => hb ((he _ _ _ _).mp h).2),
      Bool.eq_false_iff.mpr (fun h => hc ((he _ _ _ _).mp h).2),(he _ _ _ _).mpr ⟨rfl,hd⟩⟩
  exact ⟨e (u,a),e (v,l),(select_at _ _ _).mpr hl,(he _ _ _ _).mpr ⟨rfl,ha⟩,
    Bool.eq_false_iff.mpr (fun h => hu ((he _ _ _ _).mp h).1),
    Bool.eq_false_iff.mpr (fun h => hu ((he _ _ _ _).mp h).1),(he _ _ _ _).mpr ⟨rfl,hd⟩⟩

theorem edge_on (u v : Vertex) (h : Edge u v) (x : Row)
    (hu : x u = true) (hv : x v = true) : seven x = true := by
  have hh : pair u v ≤ x := by
    intro i
    by_cases ha : i = u ∨ i = v
    · rcases ha with rfl|rfl
      · simp [hu]
      simp [hv]
    simp [pair,ha]
  have and_le : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) := by decide
  have or_le : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d) := by decide
  have hs : seven (pair u v) ≤ seven x := by
    rw [seven_apply,seven_apply]
    exact or_le _ _ _ _ (or_le _ _ _ _
      (and_le _ _ _ _ (hh 3) (or_le _ _ _ _ (or_le _ _ _ _ (hh 6) (hh 1)) (hh 2)))
      (and_le _ _ _ _ (hh 4) (or_le _ _ _ _ (or_le _ _ _ _ (hh 6) (hh 0)) (hh 2))))
      (and_le _ _ _ _ (hh 5) (or_le _ _ _ _ (or_le _ _ _ _ (hh 6) (hh 0)) (hh 1)))
  unfold Edge at h
  rw [h] at hs
  exact le_antisymm (by cases seven x <;> decide) hs

theorem line_on (h : readout e (line i j) = true) {x : BitString n}
    (hi : x i = true) (hj : x j = true) : readout e x = true := by
  obtain ⟨⟨u,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨v,j⟩,rfl⟩ := e.surjective j
  obtain ⟨he,hg⟩ := ((combined_reads e.toEmbedding).pair (u,i) (v,j)).mp h
  change u = v at he
  subst v
  exact decide_eq_true ⟨u,edge_on i j hg (fun l => x (e (u,l))) hi hj⟩

def raise (s : BitString n) (i : Fin n) : BitString n := fun j => s j || decide (j = i)

theorem raise_only (s : BitString n) (i : Fin n) : ∀ l, s l ≠ raise s i l → l = i := by
  intro j hj
  by_contra hn
  exact hj (by simp [raise,hn])

theorem raise_point (i j : Fin n) : raise (point i) j = line i j := by
  funext a
  simp [point,line,raise]

theorem distinguish (hi : Select e i) (hj : ¬ Select e j) :
    ∃ s t : BitString n, ∃ l, Select e l ∧ (∀ k, s k ≠ t k → k = j) ∧
      readout e s ≠ readout e (raise s i) ∧ readout e t ≠ readout e (raise t i) ∧
      readout e (raise s l) ≠ readout e (raise t l) := by
  obtain ⟨a,l,hl,ha,hb,hc,hd⟩ := neighboring e hi hj
  have hs : readout e (point a) = false := by
    obtain ⟨u,rfl⟩ := e.surjective a
    exact (combined_reads _).point _
  have hu : readout e (raise (line a j) i) = true :=
    line_on ha (by simp [raise,line]) (by simp [raise])
  have hv : readout e (raise (line a j) l) = true :=
    line_on hd (by simp [raise,line]) (by simp [raise])
  refine ⟨point a,line a j,l,hl,?_,?_,?_,?_⟩
  · rw [← raise_point]; exact raise_only _ _
  · rw [hs,raise_point,ha]; decide
  · rw [hb,hu]; decide
  rw [raise_point,hc,hv]
  decide

/-- Keep the data inputs arbitrary. Set all selectors to false
and all common inputs to true. -/
def standby (e : I × Vertex ≃ Fin n) (s : BitString n) : BitString n :=
  fun l => if (e.symm l).2 = 6 then true
    else if (e.symm l).2 ∈ selectors then false else s l

theorem standby_dark (e : I × Vertex ≃ Fin n) (s : BitString n) :
    readout e (standby e s) = false := by
  rw [readout,combined,decide_eq_false_iff_not]
  rintro ⟨j,hj⟩
  simp [seven_apply,standby,selectors] at hj

theorem standby_lit (hi : Select e i) (s : BitString n) :
    readout e (raise (standby e s) i) = true := by
  obtain ⟨⟨j,u⟩,rfl⟩ := e.surjective i
  have hh := center_edge _ ((select_at _ _ _).mp hi)
  have he : readout e (line (e (j,6)) (e (j,u))) = true :=
    ((combined_reads _).pair (j,6) (j,u)).mpr ⟨rfl,hh⟩
  exact line_on he (by simp [raise,standby]) (by simp [raise])

theorem standby_preserves [Fintype I] (hi : source i ∈ robustSet e) (hn : ¬ Select e i)
    (s : BitString n) : standby e s i = s i := by
  obtain ⟨⟨j,u⟩,rfl⟩ := mem_robust.mp hi
  have hh : u.castSucc ∉ selectors := mt (select_at e j _).mpr hn
  simp [standby,idx,hh,unselected]

end QGCT.Gap.PairTests
