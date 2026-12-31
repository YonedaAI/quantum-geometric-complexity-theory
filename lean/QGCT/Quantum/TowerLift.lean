module

public import QGCT.Quantum.TowerMenu

/-!
# Lifting a fixed graph while retaining an arbitrary square
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k d : ℕ} {J : Type} {D E X B F : Finset (Fin m)}
    {p a b u v q : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

/-- The diagonals in F are kept free for later requests. -/
def loops (F : Finset (Fin m)) := F.image fun v => edge v v

lemma off_loop (a : Fin m) : edge a a ∈ loops F ↔ a ∈ F := by
  simp [loops,edge]

lemma loop_free : Disjoint (loops F) (arcInputs m) := by
  apply disjoint_left.mpr
  intro i hi
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  exact loop_not_arc _

def flexibleSet (E B F : Finset (Fin m)) := internal (E ∪ B) ∪ loops F

/-- On a fixed exterior, preserve every indicated graph on E with
one constant row. All entries internal to E ∪ B and unused flags vary. -/
def Lift (π : BitString (m*m) → Prop) (B F : Finset (Fin m)) (k : ℕ) :=
  ∀ E : Finset (Fin m), E.card ≤ k → Disjoint E B →
    ∀ p ∈ E, ∀ r : Fin m → Prop, ∃ z, ∀ x,
      Varies x z (flexibleSet E B F) →
        π x ∧ directedHamiltonian m x = result E p r x

theorem base (hm : 2*(k+12) ≤ m) :
    Lift (m:=m) (fun _ => True) ∅ univ k := by
  intro E he _ p hp r
  obtain ⟨G,hG⟩ := restore_menu hp le_rfl (subset_univ E) (by
    rw [card_univ,Fintype.card_fin];omega) r
  let w : BitString (m*m) := fun i => decide (G (pair i).1 (pair i).2)
  refine ⟨w,fun x h => ⟨trivial,?_⟩⟩
  let y := mix (internal E) x w
  have he' : Fixed x y (arcInputs m) := by
    intro i hi
    have hn := disjoint_right.mp (loop_free (F:=univ)) hi
    by_cases e : i ∈ internal E
    · simp [y,mix,e]
    exact (h i (by simp [flexibleSet,e,hn])).trans (by simp [y,mix,e])
  rw [same (by omega) he']
  have hy (i j : Fin m) : y (edge i j) = true ↔ fill E G x i j := by
    simp only [y,w,mix,internal_iff,pair_edge,fill]
    split <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff,← hG]
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    exact ⟨ρ,mem_cyclesOn_univ.mpr hρ,fun i _ => (hy _ _).mp (ht i)⟩
  rintro ⟨ρ,hρ,ht⟩
  exact ⟨ρ,mem_cyclesOn_univ.mp hρ,fun i => (hy _ _).mpr (ht i (mem_univ _))⟩

/-- A projection valid under every simultaneous filling of the witnesses. -/
def Projects (π : BitString (m*m) → Prop) (B : Finset (Fin m)) (d : ℕ) :=
  ∀ i ∈ eligible B, ∀ V : Finset (Fin (m*m)), i ∈ V → V.card ≤ d →
    ∃ z, ∀ x, Varies x z V → π x ∧ directedHamiltonian m x = x i

def room (d : ℕ) := 2*(2*d+12)

theorem Lift.projects (h : Lift π B F k) (hk : room d ≤ k) (hm : k+B.card ≤ m) :
    Projects π B d := by
  intro i hi V hv hs
  let X := vertices V \ B
  have hx : X.card ≤ 2*d := (card_le_card sdiff_subset).trans
    ((vertices_card _).trans (Nat.mul_le_mul_left _ hs))
  have hV : V ⊆ internal (X ∪ B) := (vertices_internal V).trans
    (internal_mono (by intro a ha; by_cases h : a ∈ B <;> simp [X,h,ha]))
  have hi' := inside hi (hV hv)
  obtain ⟨E,hE,hE',hcard⟩ := exists_subsuperset_card_eq
    (show X ⊆ Bᶜ from fun _ he => mem_compl.mpr (mem_sdiff.mp he).2)
    (show X.card ≤ room d by unfold room;omega)
    (show room d ≤ (Bᶜ).card by rw [card_compl,Fintype.card_fin];omega)
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < E.card by unfold room at hcard;omega)
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨ha,hb⟩ := internal_iff.mp hi'
  have hab : a ≠ b := by
    intro h'
    subst b
    exact loop_not_arc a (eligible_sub _ hi)
  obtain ⟨G,hG⟩ := Menu.single hE ha hb hab (by unfold room at hcard;omega)
  obtain ⟨z,hz⟩ := h E (by omega) (disjoint_left.mpr fun _ ha => mem_compl.mp (hE' ha))
    p hp (G p)
  let w := fun i => decide (G (pair i).1 (pair i).2)
  let u := mix (internal (E ∪ B)) w z
  refine ⟨u,?_⟩
  intro x hvar
  obtain ⟨h₁,h₂⟩ := hz x (fun j hj => by
    have hn := (notMem_union.mp hj).1
    have hsub : V ⊆ internal (E ∪ B) :=
      hV.trans (internal_mono (union_subset_union hE le_rfl))
    exact (hvar _ (fun h => hn (hsub h))).trans (by simp [u,mix,hn]))
  refine ⟨h₁,h₂.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [result,decide_eq_true_eq,← hG]
  apply Spans.congr
  intro c hc q hq
  by_cases e : c = p
  · simp [e,restore,fill,hp']
  by_cases hcq : c ∈ X ∧ q ∈ X
  · simp [restore,fill,e,hcq]
  have he : edge c q ∉ V := by
    intro h
    obtain ⟨hc',hq'⟩ := internal_iff.mp (hV h)
    exact hcq ⟨(mem_union.mp hc').resolve_right (mem_compl.mp (hE' hc)),
      (mem_union.mp hq').resolve_right (mem_compl.mp (hE' hq))⟩
  simp [restore,fill,e,hcq,hvar _ he,u,mix,internal_iff,hc,hq,w]

end QGCT.Quantum.Residual.Tower
