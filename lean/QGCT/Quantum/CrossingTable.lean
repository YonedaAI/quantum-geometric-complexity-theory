module

public import QGCT.Quantum.CrossingFactorization
public import QGCT.Quantum.ProbeCycles

/-!
# Reading a fixed block with variable endpoint sets

Keep a complete rectangular block of coordinates fixed at an arbitrary
table W. Two sets of external variables select possible endpoints.
The resulting predicate tests whether W contains a true entry between
the chosen sets. The extra row and column of the fixed block can have
arbitrary values. This gives a converse to the complete-block collapse.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot.Layout

variable {m : ℕ} {A B D : Finset (Fin m)}
    (L : Layout A B D) (p : ↥D) (W : BitString (m*m))
    (X Y : Finset (Fin m))

def left (p : ↥D) (A : Finset (Fin m)) := insert p.val A

def right := insert (L.perm p.val) B

def arc (u v : Fin m) : Prop :=
  if u ∈ left p A ∧ v ∈ L.right p then W (finProdFinEquiv (u,v)) = true
  else v = L.perm u ∨
    (u = p.val ∧ L.perm.symm v ∈ A ∧ L.perm.symm v ∈ X) ∨
    (u ∈ B ∧ v = L.perm p.val ∧ u ∈ Y)

open Classical in
def endpoints : BitString (m*m) :=
  fun e => decide (Function.uncurry (L.arc p W X Y) (finProdFinEquiv.symm e))

@[simp] lemma endpoints_iff (u v : Fin m) :
    L.endpoints p W X Y (finProdFinEquiv (u,v)) = true ↔ L.arc p W X Y u v := by
  classical
  simp only [endpoints,Equiv.symm_apply_apply,decide_eq_true_eq]
  rfl

theorem fixed_block {u v : Fin m} (hu : u ∈ left p A) (hv : v ∈ L.right p) :
    L.endpoints p W X Y (finProdFinEquiv (u,v)) = W (finProdFinEquiv (u,v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [L.endpoints_iff,arc,ite_eq_left ⟨hu,hv⟩]

private lemma not_right {i : Fin m} (hi : i ∈ A) : L.perm i ∉ L.right p := by
  intro h
  rcases mem_insert.mp h with h | h
  · exact disjoint_left.mp L.ad hi (L.perm.injective h ▸ p.property)
  exact disjoint_left.mp L.ab (L.first.1.mapsTo hi) h

include L in
private lemma not_left {j : Fin m} (hj : j ∈ B) : j ∉ left p A := by
  intro h
  rcases mem_insert.mp h with h | h
  · exact disjoint_left.mp L.bd hj (h ▸ p.property)
  exact disjoint_right.mp L.ab hj h

private lemma cross_out {ρ : Perm (Fin m)} (hc : ρ.IsCycleOn Set.univ)
    {S : Finset (Fin m)} (hs : S.Nonempty) (hp : p.val ∉ S) :
    ∃ i ∈ S, ρ i ∉ S := by
  obtain ⟨i,hi⟩ := hs
  by_contra! h
  exact Pivot.leaves (S := (↑S : Set (Fin m))) (fun _ hx => h _ hx) hi hp
    (hc.2 (Set.mem_univ _) (Set.mem_univ _))

private lemma endpoint_witness (ha : A.Nonempty) (hb : B.Nonempty)
    {ρ : Perm (Fin m)} (hc : ρ.IsCycleOn Set.univ)
    (hs : ∀ r, L.arc p W X Y r (ρ r)) :
    ∃ i ∈ A, ∃ j ∈ B, i ∈ X ∧ j ∈ Y ∧ W (finProdFinEquiv (i,L.perm j)) = true := by
  obtain ⟨i,hi,hi'⟩ := cross_out p hc ha (disjoint_right.mp L.ad p.property)
  obtain ⟨j,hj,hj'⟩ := cross_out p hc hb (disjoint_right.mp L.bd p.property)
  have hbrow (b) (h : b ∈ B) : ρ b = L.perm b ∨ ρ b = L.perm p.val ∧ b ∈ Y := by
    have hx := hs b
    rw [arc,ite_eq_right (fun he => L.not_left p h he.1)] at hx
    rcases hx with h | ⟨he,_⟩ | ⟨_,he,hy⟩
    · exact Or.inl h
    · exact (L.not_left p h (mem_insert.mpr (Or.inl he))).elim
    exact Or.inr ⟨he,hy⟩
  have hje := (hbrow j hj).resolve_left (fun h => hj' (h ▸ L.second.1.mapsTo hj))
  have hX : i ∈ X := by
    obtain ⟨r,hr⟩ := ρ.surjective (L.perm i)
    have h := hs r
    rw [hr,arc,ite_eq_right (fun he => L.not_right p hi he.2)] at h
    rcases h with h | ⟨_,_,h⟩ | ⟨_,h,_⟩
    · obtain rfl := L.perm.injective h
      exact (hi' (hr ▸ L.first.1.mapsTo hi)).elim
    · simpa using h
    · exact (disjoint_right.mp L.ad p.property (L.perm.injective h ▸ hi)).elim
  have hright : ρ i ∈ L.right p := by
    by_contra h
    have hx := hs i
    rw [arc,ite_eq_right (fun he => h he.2)] at hx
    rcases hx with he | ⟨he,_⟩ | ⟨h',_⟩
    · exact hi' (he ▸ L.first.1.mapsTo hi)
    · exact disjoint_right.mp L.ad p.property (he ▸ hi)
    exact disjoint_left.mp L.ab hi h'
  have hib : ρ i ∈ B := (mem_insert.mp hright).resolve_left fun h =>
    disjoint_right.mp L.ab hj (ρ.injective (h.trans hje.1.symm) ▸ hi)
  obtain ⟨b,hb,he⟩ := L.second.1.surjOn hib
  have heq : b = j := by
    rcases hbrow b hb with h | ⟨h,_⟩
    · exact (disjoint_right.mp L.ab hb (ρ.injective (h.trans he).symm ▸ hi)).elim
    exact ρ.injective (h.trans hje.1.symm)
  have htable := hs i
  rw [arc,ite_eq_left ⟨mem_insert_of_mem hi,hright⟩] at htable
  subst b
  exact ⟨i,hi,j,hj,hX,hje.2,he ▸ htable⟩


theorem endpoint_table (ha : A.Nonempty) (hb : B.Nonempty) :
    directedHamiltonian m (L.endpoints p W X Y) = true ↔
      ∃ i ∈ A, ∃ j ∈ B, i ∈ X ∧ j ∈ Y ∧ W (finProdFinEquiv (i,L.perm j)) = true := by
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,hc,h⟩
    exact L.endpoint_witness p W X Y ha hb hc (fun r => (L.endpoints_iff _ _ _ _ _ _).mp (h r))
  rintro ⟨i,hi,j,hj,hX,hY,hW⟩
  have hip : i ≠ p.val := fun he => disjoint_right.mp L.ad p.property (he ▸ hi)
  have hij : i ≠ j := fun he => disjoint_right.mp L.ab hj (he ▸ hi)
  have hjp : j ≠ p.val := fun he => disjoint_right.mp L.bd p.property (he ▸ hj)
  refine ⟨_,L.joins ⟨i,hi⟩ ⟨j,hj⟩ p,fun r => ?_⟩
  change L.endpoints p W X Y (finProdFinEquiv (r,(L.perm * swap i j * swap j p.val) r)) = true
  rw [L.endpoints_iff,Perm.mul_apply,Perm.mul_apply]
  by_cases hi' : r = i
  · rw [hi',swap_apply_of_ne_of_ne hij hip,swap_apply_left,arc,
      ite_eq_left ⟨mem_insert_of_mem hi,mem_insert_of_mem (L.second.1.mapsTo hj)⟩]
    exact hW
  by_cases hj' : r = j
  · rw [hj',swap_apply_left,swap_apply_of_ne_of_ne hip.symm hjp.symm,arc,
      ite_eq_right (fun h => L.not_left p hj h.1)]
    exact Or.inr (Or.inr ⟨hj,rfl,hY⟩)
  by_cases hp : r = p.val
  · rw [hp,swap_apply_right,swap_apply_right,arc,ite_eq_right (fun h => L.not_right p hi h.2)]
    exact Or.inr (Or.inl ⟨rfl,by simpa using hi,by simpa using hX⟩)
  rw [swap_apply_of_ne_of_ne hj' hp,swap_apply_of_ne_of_ne hi' hj',arc,
    ite_eq_right (fun h => L.not_right p ((mem_insert.mp h.1).resolve_left hp) h.2)]
  exact Or.inl rfl

theorem singleton_table {i j : Fin m} (hi : i ∈ A) (hj : j ∈ B) :
    directedHamiltonian m (L.endpoints p W {i} {j}) = W (finProdFinEquiv (i,L.perm j)) := by
  apply Bool.eq_iff_iff.mpr
  rw [L.endpoint_table p W _ _ ⟨i,hi⟩ ⟨j,hj⟩]
  constructor
  · rintro ⟨i',_,j',_,hi',hj',hh⟩
    rwa [mem_singleton.mp hi',mem_singleton.mp hj'] at hh
  exact fun h => ⟨i,hi,j,hj,mem_singleton_self _,mem_singleton_self _,h⟩

end QGCT.Quantum.Pivot.Layout
