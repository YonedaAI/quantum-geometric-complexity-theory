module

public import QGCT.Quantum.BridgeInstall

/-!
# A joint three-row and random-access panel

The ordinary mode produces the three-row test. From that very input,
changing only the prescribed address coordinates can make any data
bit pivotal. Changing a data bit never alters any other coordinate.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Shield
open QGCT.Quantum.Scope

namespace QGCT.Quantum.Bridge

variable {m k : ℕ} {J : Type} {D X B : Finset (Fin m)} {p : Fin m}
    {i j l : Fin (m*m)} {L : Finset (Fin (m*m))} {read : J → BitString (m*m) → Bool}

def Pivotal (L : Finset (Fin (m*m))) (x : BitString (m*m)) (i : Fin (m*m)) : Prop :=
  ∃ y z, Varies x y L ∧ Varies y z {i} ∧ directedHamiltonian m y ≠ directedHamiltonian m z

namespace Device

variable (A : Device univ X p ∅ L read)

open Classical in
def word (s : J) (x : BitString (m*m)) (t : Fin (m*m)) :=
  let e := (finProdFinEquiv.symm t : Arc m)
  decide (A.graph s x e.1 e.2)

lemma word_edge (s : J) (x : BitString (m*m)) (a b : Fin m) :
    A.word s x (edge a b) = true ↔ A.graph s x a b := by
  simp only [word,edge,Equiv.symm_apply_apply,decide_eq_true_eq]

lemma word_read (s : J) (x : BitString (m*m)) :
    directedHamiltonian m (A.word s x) = read s x := by
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff,← A.spans]
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    exact ⟨ρ,mem_cyclesOn_univ.mpr hρ,fun i _ => (A.word_edge _ _ _ _).mp (ht i)⟩
  rintro ⟨ρ,hρ,ht⟩
  exact ⟨ρ,mem_cyclesOn_univ.mp hρ,fun i => (A.word_edge _ _ _ _).mpr (ht i (mem_univ _))⟩

lemma word_data (s : J) (x : BitString (m*m)) (t) (ht : t ∈ internal X) :
    A.word s x t = x t := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨ha,hb⟩ := internal_iff.mp ht
  exact Bool.eq_iff_iff.mpr ((A.word_edge _ _ _ _).trans (A.data _ _ _ _ ha hb))

lemma word_input (s : J) (x y : BitString (m*m)) (t) (ht : x t = y t) :
    A.word s x t = A.word s y t := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  exact Bool.eq_iff_iff.mpr ((A.word_edge _ _ _ _).trans
    ((A.input s x y a b (mem_univ _) (mem_univ _) (fun _ _ => ht)).trans
      (A.word_edge _ _ _ _).symm))

lemma word_program (s t : J) (x : BitString (m*m)) : Varies (A.word s x) (A.word t x) L := by
  intro r hr
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective r
  exact Bool.eq_iff_iff.mpr ((A.word_edge _ _ _ _).trans
    ((A.program s t x a b (mem_univ _) (mem_univ _) (notMem_empty _) hr).trans
      (A.word_edge _ _ _ _).symm))

lemma pivotal (s t : J) (x : BitString (m*m)) (h : ∀ y, read t y = y i) :
    Pivotal L (A.word s x) i := by
  let y := Function.update x i (!x i)
  refine ⟨A.word t x,A.word t y,A.word_program _ _ _,?_,?_⟩
  · intro r hr
    exact A.word_input _ _ _ _ (Function.update_of_ne (fun e => hr (mem_singleton.mpr e)) _ _).symm
  rw [A.word_read,A.word_read,h,h]
  simp [y]

end Device

def modes (X : Finset (Fin m)) := Option ↥(arcInputs m ∩ internal X)

def query (i j l : Fin (m*m)) (s : modes X) (x : BitString (m*m)) : Bool :=
  match s with
  | none => (x i && x l) || x j
  | some a => x a.val

private lemma initial (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hs : X ⊆ D) (hm : 2*(X.card+12) ≤ D.card) (s : modes X) :
    Menu D X (query i j l s) := by
  cases s with
  | some r =>
    obtain ⟨t,ht⟩ := r
    obtain ⟨ha,hx⟩ := mem_inter.mp ht
    obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp ha
    exact Menu.single hs (internal_iff.mp hx).1 (internal_iff.mp hx).2 (mem_activeArcs.mp hav).1 hm
  | none =>
    obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨g,d⟩,hgd,rfl⟩ := mem_image.mp hj
    obtain ⟨⟨b,e⟩,hbe,rfl⟩ := mem_image.mp hl
    obtain ⟨ha,hv⟩ := internal_iff.mp hxi
    obtain ⟨hg,hd⟩ := internal_iff.mp hxj
    obtain ⟨hb,he⟩ := internal_iff.mp hxl
    let T : Finset (Fin (m*m)) := {edge a v,edge g d}
    have hh : a ∈ vertices T ∧ v ∈ vertices T := incident (mem_insert_self _ _)
    have hh' : g ∈ vertices T ∧ d ∈ vertices T := incident (mem_insert_of_mem (mem_singleton_self _))
    have hh'' : b ∉ vertices T ∧ e ∉ vertices T := misses ho
    have hf : Fresh a v g d b e := by
      have := (mem_activeArcs.mp hbe).1
      constructor <;> grind
    exact Menu.triple hs ha hv hg hd hb he (mem_activeArcs.mp hav).1 (mem_activeArcs.mp hgd).1
      (fun h => hne (congrArg finProdFinEquiv h)) hf (by omega)

theorem address_in (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hX : X.card ≤ k) (hc : Room B L (reserve k)) :
    ∃ g : BitString (m*m) → BitString (m*m),
      (∀ x, directedHamiltonian m (g x) = ((x i && x l) || x j)) ∧
      (∀ x r, r ∈ internal (B ∪ X) → g x r = x r) ∧
      (∀ x y r, x r = y r → g x r = g y r) ∧
      (∀ x r, r ∈ arcInputs m → r ∈ internal X → Pivotal L (g x) r) := by
  obtain ⟨p,⟨A⟩⟩ := install_in (read:=query (X:=X) i j l) hX disjoint_sdiff
    (hc.mono sdiff_subset le_rfl)
    (fun _ => initial hi hj hl hne ho hxi hxj hxl)
  have h : B \ X ∪ X = B ∪ X := by ext; simp
  refine ⟨A.word none,A.word_read none,?_,A.word_input none,?_⟩
  · exact fun x r hr => A.word_data _ _ _ (by rw [h]; exact hr)
  intro x r hr hx
  exact A.pivotal none (some ⟨r,mem_inter.mpr ⟨hr,hx⟩⟩) x (fun _ => rfl)

theorem address (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hX : X.card ≤ k) (hL : L ⊆ arcInputs m)
    (hc : 2*(B.card+reserve k)*m < L.card) :
    ∃ g : BitString (m*m) → BitString (m*m),
      (∀ x, directedHamiltonian m (g x) = ((x i && x l) || x j)) ∧
      (∀ x r, r ∈ internal (B ∪ X) → g x r = x r) ∧
      (∀ x y r, x r = y r → g x r = g y r) ∧
      (∀ x r, r ∈ arcInputs m → r ∈ internal X → Pivotal L (g x) r) :=
  address_in hi hj hl hne ho hxi hxj hxl hX (Room.of_count hL hc)

end QGCT.Quantum.Bridge
