module

public import QGCT.Quantum.ShieldSurvival
public import QGCT.Quantum.ScopeReadout

/-!
# Three rows under arbitrary prescriptions on a large vertex set

Fix three off-diagonal entries of an arbitrary square submatrix.
Only the third needs fresh endpoints relative to the first two.
One common choice outside the submatrix produces the three-row
projection for every filling of the submatrix.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope

namespace QGCT.Quantum.Shield

variable {m : ℕ} {X : Finset (Fin m)} {a v g d b e : Fin m}
    {i j l : Fin (m*m)}

def internal (X : Finset (Fin m)) := (X ×ˢ X).image (finProdFinEquiv : Arc m ≃ _)

@[simp] lemma internal_iff {a b : Fin m} : edge a b ∈ internal X ↔ a ∈ X ∧ b ∈ X := by
  simp [internal,edge]

lemma internal_mono {Y : Finset (Fin m)} (h : X ⊆ Y) : internal X ⊆ internal Y :=
  image_mono finProdFinEquiv (product_subset_product h h)

lemma vertices_internal (S : Finset (Fin (m*m))) : S ⊆ internal (vertices S) := by
  intro i hi
  obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact internal_iff.mpr (incident hi)

def splice (X : Finset (Fin m)) (x z : BitString (m*m)) (t : Fin (m*m)) :=
  if t ∈ internal X then x t else z t

lemma own (x z : BitString (m*m)) (hi : i ∈ internal X) : splice X x z i = x i := by
  rw [splice,ite_eq_left hi]

theorem selector (ha : a ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (hb : b ∈ X) (he : e ∈ X) (hav : a ≠ v) (hgd : g ≠ d) (hij : (a,v) ≠ (g,d))
    (hf : Fresh a v g d b e) (hm : 2*(X.card+9) ≤ m) :
    ∃ z : BitString (m*m), ∀ x, directedHamiltonian m (splice X x z) =
      ((x (edge a v) && x (edge b e)) || x (edge g d)) := by
  obtain ⟨u,p,Q,h⟩ := place ha hv hg hd hb he hav hgd hij hf hm
  obtain ⟨P,hP⟩ := h.alternate
  let z (t : Fin (m*m)) :=
    let w := (finProdFinEquiv.symm t : Arc m)
    decide (w.2 = Q w.1 ∨ w.2 = P w.1)
  refine ⟨z,fun x => ?_⟩
  have row (r s : Fin m) : splice X x z (edge r s) = true ↔
      if r ∈ X ∧ s ∈ X then x (edge r s) = true else (s = Q r ∨ s = P r) := by
    simp only [splice,internal_iff]
    by_cases ht : r ∈ X ∧ s ∈ X
    · simp only [ite_eq_left ht]
    simp only [ite_eq_right ht,z,edge,Equiv.symm_apply_apply,decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨ρ,hρ,hr⟩
    have valid (r) := (row r (ρ r)).mp (hr r)
    have hs (r) : ρ r = Q r ∨ ρ r = P r ∨ (r ∈ X ∧ ρ r ∈ X) := by
      by_cases ht : r ∈ X ∧ ρ r ∈ X
      · exact Or.inr (Or.inr ht)
      exact (show ρ r = Q r ∨ ρ r = P r by simpa only [ite_eq_right ht] using valid r).imp id Or.inl
    rcases h.survives hP hρ hs with ⟨hx,hl⟩ | hy
    · left
      constructor
      · simpa only [hx,ha,hv,and_self,ite_true] using valid a
      simpa only [hl,hb,he,and_self,ite_true] using valid b
    right
    simpa only [hy,hg,hd,and_self,ite_true] using valid g
  rintro (⟨hx,hl⟩ | hy)
  · refine ⟨Q,mem_cyclesOn_univ.mp h.cycle.first,fun r => (row _ _).mpr ?_⟩
    split
    · rename_i ht
      rcases h.first_dirty ht.1 ht.2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · rw [h₂,h₁,hx]
      rw [h₂,h₁,hl]
    exact Or.inl rfl
  refine ⟨P,hP.cycle,fun r => (row _ _).mpr ?_⟩
  split
  · rename_i ht
    obtain ⟨h₁,h₂⟩ := h.second_dirty hP ht.1 ht.2
    rw [h₂,h₁,hy]
  exact Or.inr rfl

def Apart (i j l : Fin (m*m)) : Prop := l ∉ near {i,j}

lemma distinct (hl : l ∈ arcInputs m)
    (ho : Apart i j l) : l ≠ i ∧ l ≠ j := by
  obtain ⟨⟨b,e⟩,_,rfl⟩ := mem_image.mp hl
  have hm := (misses ho).1
  exact ⟨fun he => hm (incident (show edge b e ∈ ({i,j} : Finset _) from
      he.symm ▸ mem_insert_self _ _)).1,
    fun he => hm (incident (show edge b e ∈ ({i,j} : Finset _) from
      he.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩

theorem project (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l)
    (hxi : i ∈ internal X) (hxj : j ∈ internal X) (hxl : l ∈ internal X)
    (hm : 2*(X.card+9) ≤ m) :
    ∃ z : BitString (m*m), ∀ x, directedHamiltonian m (splice X x z) =
      ((x i && x l) || x j) := by
  obtain ⟨⟨a,v⟩,hav,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨g,d⟩,hgd,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨b,e⟩,hbe,rfl⟩ := mem_image.mp hl
  obtain ⟨ha,hv⟩ := internal_iff.mp hxi
  obtain ⟨hg,hd⟩ := internal_iff.mp hxj
  obtain ⟨hb,he⟩ := internal_iff.mp hxl
  have hh : a ∈ vertices ({edge a v,edge g d} : Finset _) ∧
      v ∈ vertices ({edge a v,edge g d} : Finset _) := incident (mem_insert_self _ _)
  have hh' : g ∈ vertices ({edge a v,edge g d} : Finset _) ∧
      d ∈ vertices ({edge a v,edge g d} : Finset _) :=
    incident (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hb',he'⟩ := misses ho
  exact selector ha hv hg hd hb he (mem_activeArcs.mp hav).1 (mem_activeArcs.mp hgd).1
    (fun h => hne (congrArg finProdFinEquiv h))
    ⟨(ne_of_mem_of_not_mem hh.1 hb').symm,(ne_of_mem_of_not_mem hh.2 hb').symm,
     (ne_of_mem_of_not_mem hh'.1 hb').symm,(ne_of_mem_of_not_mem hh'.2 hb').symm,
     (ne_of_mem_of_not_mem hh.1 he').symm,(ne_of_mem_of_not_mem hh.2 he').symm,
     (ne_of_mem_of_not_mem hh'.1 he').symm,(ne_of_mem_of_not_mem hh'.2 he').symm,
     (mem_activeArcs.mp hbe).1⟩ hm

theorem test (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hne : i ≠ j) (ho : Apart i j l) (R : Finset (Fin (m*m))) (z : BitString (m*m))
    (hm : 2*((vertices R).card+15) ≤ m) :
    ThreeRows (directedHamiltonian m) i j l R z := by
  let S := ({i,j,l} : Finset (Fin (m*m)))
  let X := vertices R ∪ vertices S
  have hc : S.card ≤ 3 := by
    have := card_insert_le i ({j,l} : Finset _)
    have := card_insert_le j ({l} : Finset _)
    have := card_singleton l
    unfold S
    omega
  have hX : 2*(X.card+9) ≤ m := by
    have := vertices_card S
    have := card_union_le (vertices R) (vertices S)
    unfold X
    omega
  have hR : R ⊆ internal X := (vertices_internal _).trans (internal_mono subset_union_left)
  have hS : S ⊆ internal X := (vertices_internal _).trans (internal_mono subset_union_right)
  obtain ⟨w,hw⟩ := project hi hj hl hne ho (hS (by simp [S])) (hS (by simp [S]))
    (hS (by simp [S])) hX
  refine ⟨splice X z w, fun _ h => own _ _ (hR h),?_⟩
  intro a b c
  have ht : table i j l (splice X z w) a b c = splice X (table i j l z a b c) w := by
    funext t
    by_cases ht : t ∈ S
    · rw [own _ _ (hS ht)]
      simp only [table, own _ _ (hS ht)]
    simp only [S,mem_insert,mem_singleton,not_or] at ht
    simp [table,splice,ht.1,ht.2.1,ht.2.2]
  obtain ⟨h₁,h₂⟩ := distinct hl ho
  rw [ht,hw]
  simp [table,hne.symm,h₁,h₂]

end QGCT.Quantum.Shield
