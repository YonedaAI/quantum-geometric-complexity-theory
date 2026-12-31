module

public import QGCT.Quantum.ResidualEnabled

/-!
# Returning from an address mode to a smaller spanning cycle problem
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m t : ℕ} {J : Type} {D E X W F Y : Finset (Fin m)}
    {p a b q : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {x y : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

/-- Read a graph with one row replaced by a prescribed backup row. -/
def restore (p : Fin m) (r : Fin m → Prop) (x : BitString (m*m)) : Graph m :=
  fun i j => if i = p then r j else x (edge i j) = true

def result (E : Finset (Fin m)) (p : Fin m) (r : Fin m → Prop) (x : BitString (m*m)) :=
  decide (Spans E (restore p r x))

private lemma attach (hp : p ∈ E) (hq : q ∉ E) (r : Fin m → Prop) :
    Nonempty (Device (insert q E) E q ∅ ∅ (fun _ : Unit => result E p r)) := by
  let g : Graph m := fun i j => if i = p then j = q else i = q ∧ j ∈ E ∧ r j
  refine ⟨⟨fun _ x => fill E g x,subset_insert _ _,mem_insert_self _ _,hq,?_,?_,?_,?_,?_⟩⟩
  · intro _ x
    rw [result,decide_eq_true_eq,← inserted hp hq]
    constructor
    · rintro ⟨ρ,hρ,ht⟩
      have hs : fill E g x (ρ.symm q) q := by
        simpa only [Equiv.apply_symm_apply] using ht (ρ.symm q)
          ((mem_cyclesOn.mp hρ).1.inv.1.mapsTo (mem_insert_self _ _))
      have he : ρ.symm q = p := by unfold fill g at hs;grind
      have hh : ρ p = q := by rw [← he,Equiv.apply_symm_apply]
      refine ⟨ρ,hρ,fun i hi => ?_⟩
      have hh' (h : ρ i = q) : i = p := ρ.injective (h.trans hh.symm)
      have ht' := ht i hi
      simp only [fill,g] at ht'
      simp only [graft,restore]
      grind
    exact fun h => h.mono (by
      intro i hi j hj h
      unfold graft restore at h
      simp only [fill,g]
      simp only [mem_insert] at hi
      grind)
  · intro s x i j hi hj
    simp [fill,hi,hj]
  · intro s t x y j _
    simp [fill,hq]
  · intro s x y i j hi hj h
    unfold fill
    grind
  exact fun _ _ _ _ _ _ _ _ _ => Iff.rfl

private lemma enlargeTo {A : Device E X p ∅ S read} (he : E ⊆ D) (hy : Y ⊆ D)
    (hd : Disjoint E Y) (hm : E.card+2*Y.card ≤ D.card) :
    Nonempty (Device D (Y ∪ X) p ∅ S read) := by
  induction Y using Finset.induction_on generalizing E X with
  | empty =>
    rw [empty_union]
    have work (W : Finset (Fin m)) : Nonempty (Device (W ∪ E) X p ∅ S read) := by
      induction W using Finset.induction_on with
      | empty => rw [empty_union];exact ⟨A⟩
      | @insert i W _ ih =>
        rw [insert_union]
        by_cases hi : i ∈ W ∪ E
        · rw [insert_eq_of_mem hi];exact ih
        obtain ⟨C⟩ := ih
        exact ⟨C.pad hi⟩
    simpa [union_eq_left.mpr he] using work D
  | @insert i Y hi ih =>
    have hi' : i ∉ E := disjoint_right.mp hd (mem_insert_self _ _)
    have hh : Disjoint E Y := hd.mono_right (subset_insert _ _)
    rw [card_insert_of_notMem hi] at hm
    obtain ⟨w,hwD,hw⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert i E ∪ Y).card < D.card by
        have := card_union_le (insert i E) Y
        have := card_insert_le i E
        omega)
    obtain ⟨hw,hw'⟩ := notMem_union.mp hw
    rw [insert_union,← union_insert]
    apply ih (A:=A.enlarge hi' hw) (insert_subset hwD (insert_subset (hy (mem_insert_self _ _)) he))
      ((subset_insert _ _).trans hy)
    · simp [hw',hi,hh]
    rw [card_insert_of_notMem hw,card_insert_of_notMem hi']
    omega

theorem restore_menu (hp : p ∈ E) (he : E ⊆ X) (hx : X ⊆ D)
    (hm : 2*(X.card+12) ≤ D.card) (r : Fin m → Prop) :
    Menu D X (result E p r) := by
  obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card (show X.card < D.card by omega)
  have hn : q ∉ E := fun h => hq' (he h)
  obtain ⟨A⟩ := attach hp hn r
  obtain ⟨G⟩ := enlargeTo (A:=A) (insert_subset hq (he.trans hx))
    (sdiff_subset.trans hx : X \ E ⊆ D) (by simp [hq',(show Disjoint E (X \ E) from Disjoint.symm sdiff_disjoint)]) (by
      rw [card_insert_of_notMem hn]
      have := card_sdiff_add_card_eq_card he
      omega)
  have hu : X \ E ∪ E = X := sdiff_union_of_subset he
  rw [hu] at G
  refine ⟨G.graph () (fun _ => false),fun x => Iff.trans ?_ (G.spans () x)⟩
  apply Spans.congr
  intro i hi j hj
  by_cases h : i ∈ X ∧ j ∈ X
  · rw [fill,ite_eq_left h,G.data _ _ _ _ h.1 h.2]
  rw [fill,ite_eq_right h]
  exact G.input _ _ _ _ _ hi hj fun a b => (h ⟨a,b⟩).elim

end QGCT.Quantum.Residual.Tower
