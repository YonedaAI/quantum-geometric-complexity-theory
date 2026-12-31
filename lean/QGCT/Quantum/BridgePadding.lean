module

public import QGCT.Quantum.BridgeProgram

/-!
# Adding dormant data positions

Each extra data vertex receives an isolated predecessor and successor.
The full square of data entries becomes freely specifiable, while the
function tested by each operating mode stays exactly the same.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m : ℕ} {J : Type} {D X Y : Finset (Fin m)} {p u w : Fin m}
    {L : Finset (Fin (m*m))} {read : J → BitString (m*m) → Bool}

def addPoint (D X : Finset (Fin m)) (G : Graph m) (p u w : Fin m)
    (x : BitString (m*m)) : Graph m := fun i j =>
  if i = p then j = u else if i = w then j ∈ D ∧ G p j
  else if i = u then j = w ∨ (j ∈ insert u X ∧ x (edge u j) = true)
  else if j = u then i ∈ X ∧ x (edge i u) = true
  else j ∈ D ∧ G i j

lemma accept_point {G : Graph m} {x : BitString (m*m)} (hp : p ∈ D)
    (hu : u ∉ D) (hw : w ∉ insert u D) (hs : X ⊆ D) :
    Spans (insert w (insert u D)) (addPoint D X G p u w x) ↔ Spans D G := by
  have hsub := insert_subset_insert u hs
  have hwu := (not_or.mp (mt mem_insert.mpr hw)).1
  have hw' := (not_or.mp (mt mem_insert.mpr hw)).2
  have hwX : w ∉ insert u X := fun h => hw (hsub h)
  rw [← inserted hp hu,← inserted (mem_insert_self _ _) hw]
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    have hp' : ρ p = u := by simpa [addPoint] using ht p (by simp [hp])
    have hw₁ : ρ u = w := by
      have he : addPoint D X G p u w x (ρ.symm w) w := by
        simpa only [Equiv.apply_symm_apply] using ht (ρ.symm w)
          ((mem_cyclesOn.mp hρ).1.inv.1.mapsTo (mem_insert_self _ _))
      apply (ρ.symm_apply_eq.mp _).symm
      unfold addPoint at he
      grind
    refine ⟨ρ,hρ,fun i hi => ?_⟩
    have h := ht i hi
    have h' (h : ρ i = u) : i = p := ρ.injective (h.trans hp'.symm)
    simp only [addPoint] at h
    simp only [graft,mem_insert]
    grind
  refine fun h => h.mono ?_
  intro i hi j hj he
  simp only [graft,mem_insert] at he
  unfold addPoint
  grind

namespace Device

variable (A : Device D X p ∅ L read)

def enlarge (hu : u ∉ D) (hw : w ∉ insert u D) :
    Device (insert w (insert u D)) (insert u X) p ∅ L read where
  graph s x := addPoint D X (A.graph s x) p u w x
  sub := (insert_subset_insert u A.sub).trans (subset_insert _ _)
  backup := mem_insert_of_mem (mem_insert_of_mem A.backup)
  clean := by simp [ne_of_mem_of_not_mem A.backup hu,A.clean]
  spans s x := (accept_point A.backup hu hw A.sub).trans (A.spans s x)
  data s x i j hi hj := by
    have hp := A.backup
    have hn := A.clean
    have hs := A.sub
    have hw' : w ∉ insert u X := fun he => hw (insert_subset_insert _ hs he)
    have hh := A.data s x i j
    simp only [mem_insert] at hi hj hw hw'
    simp only [addPoint,mem_insert]
    grind
  constant s t x y j _ := by simp [addPoint]
  input s x y i j hi hj he := by
    have hh := A.input s x y i j
    have ht := A.constant s s x y j
    simp only [mem_insert] at hi hj he hw
    simp only [addPoint,mem_insert]
    grind
  program s t x i j hi hj _ hl := by
    have hh : i ∈ D → j ∈ D → (A.graph s x i j ↔ A.graph t x i j) :=
      fun h₁ h₂ => A.program s t x i j h₁ h₂ (notMem_empty _) hl
    have ht := A.constant s t x x j
    simp only [mem_insert] at hi hj
    unfold addPoint
    grind

def pad (hu : u ∉ D) : Device (insert u D) X p ∅ L read where
  graph s x := graft D (A.graph s x) p u
  sub := A.sub.trans (subset_insert _ _)
  backup := mem_insert_of_mem A.backup
  clean := A.clean
  spans s x := (inserted A.backup hu).trans (A.spans s x)
  data s x i j hi hj := by
    rw [graft,ite_eq_right (ne_of_mem_of_not_mem hi A.clean),
      ite_eq_right (ne_of_mem_of_not_mem (A.sub hi) hu),and_iff_right (A.sub hj)]
    exact A.data _ _ _ _ hi hj
  constant s t x y j _ := by simp [graft]
  input s x y i j hi hj he := by
    have hh := A.input s x y i j
    have ht := A.constant s s x y j
    simp only [mem_insert] at hi
    unfold graft
    grind
  program s t x i j hi hj _ hl := by
    have hh : i ∈ D → j ∈ D → (A.graph s x i j ↔ A.graph t x i j) :=
      fun h₁ h₂ => A.program s t x i j h₁ h₂ (notMem_empty _) hl
    have ht := A.constant s t x x j
    simp only [mem_insert] at hi
    unfold graft
    grind

include A in
private lemma fill (Z : Finset (Fin m)) : Nonempty (Device (Z ∪ D) X p ∅ L read) := by
  induction Z using Finset.induction_on with
  | empty => rw [empty_union];exact ⟨A⟩
  | @insert i Z _ ih =>
    rw [insert_union]
    obtain ⟨B⟩ := ih
    by_cases hi : i ∈ Z ∪ D
    · rw [insert_eq_of_mem hi];exact ⟨B⟩
    exact ⟨B.pad hi⟩

include A in
theorem expand (hd : Disjoint D Y) (hm : D.card+2*Y.card ≤ m) :
    Nonempty (Device univ (Y ∪ X) p ∅ L read) := by
  induction Y using Finset.induction_on generalizing D X with
  | empty =>
    rw [empty_union]
    simpa using A.fill univ
  | @insert i Y hi ih =>
    have hi' : i ∉ D := disjoint_right.mp hd (mem_insert_self _ _)
    have hh : Disjoint D Y := hd.mono_right (subset_insert _ _)
    rw [card_insert_of_notMem hi] at hm
    obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert i D ∪ Y).card < (univ : Finset (Fin m)).card by
        have := card_union_le (insert i D) Y
        have := card_insert_le i D
        rw [card_univ,Fintype.card_fin]
        omega)
    obtain ⟨hw,hw'⟩ := notMem_union.mp hw
    rw [insert_union,← union_insert]
    apply ih (A.enlarge hi' hw)
    · simp [hw',hi,hh]
    rw [card_insert_of_notMem hw,card_insert_of_notMem hi']
    omega

end Device
end QGCT.Quantum.Bridge
