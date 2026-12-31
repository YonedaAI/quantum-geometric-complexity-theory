module

public import QGCT.Quantum.ProbeCompression

/-!
# Three cycles for a common family of disjoint probes

Each of A, B and D carries a cycle under one permutation. Redirecting the
successors of i in A, j in B and p in D cyclically joins all three tours.
The same permutation works for every choice of the three positions.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot

variable {m : ℕ} {A B D : Finset (Fin m)} {σ : Perm (Fin m)}

private lemma cycle_congr {τ : Perm (Fin m)} {S : Set (Fin m)}
    (hs : τ.IsCycleOn S) (he : Set.EqOn τ σ S) : σ.IsCycleOn S := by
  refine ⟨hs.1.congr he,fun i hi j hj => ?_⟩
  obtain ⟨n,rfl⟩ := (hs.2 hi hj).exists_nat_pow_eq
  clear hj
  induction n with
  | zero => rw [pow_zero,one_apply]
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,he ((hs.1.mapsTo.perm_pow n) hi)]
    exact ih.apply_right

lemma leaves {S : Set (Fin m)} {i j : Fin m}
    (hs : Set.MapsTo σ S S) (hi : i ∈ S) (hj : j ∉ S) : ¬σ.SameCycle i j := by
  intro h
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  exact hj ((hs.perm_pow n) hi)

private lemma join {S T : Set (Fin m)} {i j : Fin m}
    (hs : σ.IsCycleOn S) (ht : σ.IsCycleOn T) (hi : i ∈ S) (hj : j ∈ T)
    (hj' : j ∉ S) : (σ * swap i j).IsCycleOn (S ∪ T) := by
  have hne := leaves hs.1.mapsTo hi hj'
  have hjoin := sameCycle_mul_swap_of_not_sameCycle hne
  have hall (x : Fin m) (hx : x ∈ S ∪ T) : (σ * swap i j).SameCycle i x := by
    rcases hx with hx | hx
    · exact sameCycle_mul_swap_of_sameCycle hne (hs.2 hi hx)
    · apply hjoin.trans
      rw [swap_comm i j]
      exact sameCycle_mul_swap_of_sameCycle (fun h => hne h.symm) (ht.2 hj hx)
  exact ⟨(hs.1.union ht.1 σ.injective.injOn).comp (bijOn_swap (Or.inl hi) (Or.inr hj)),
    fun x hx y hy => (hall x hx).symm.trans (hall y hy)⟩

structure Layout (A B D : Finset (Fin m)) where
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  cover : A ∪ B ∪ D = univ
  perm : Perm (Fin m)
  first : perm.IsCycleOn A
  second : perm.IsCycleOn B
  third : perm.IsCycleOn D

private lemma fixed {S : Finset (Fin m)} {i : Fin m} (h : σ.supportFinset ⊆ S)
    (hi : i ∉ S) : σ i = i := by
  by_contra he
  exact hi (h (mem_supportFinset_iff.mpr he))

theorem layout_exists (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hall : A ∪ B ∪ D = univ) : Nonempty (Layout A B D) := by
  obtain ⟨f,hf,hf'⟩ := A.exists_cycleOn
  obtain ⟨g,hg,hg'⟩ := B.exists_cycleOn
  obtain ⟨h,hh,hh'⟩ := D.exists_cycleOn
  refine ⟨⟨hab,had,hbd,hall,f*g*h,cycle_congr hf ?_,cycle_congr hg ?_,cycle_congr hh ?_⟩⟩
  · intro i hi
    simp [Perm.mul_apply,fixed hh' (disjoint_left.mp had hi),
      fixed hg' (disjoint_left.mp hab hi)]
  · intro i hi
    simp [Perm.mul_apply,fixed hh' (disjoint_left.mp hbd hi),
      fixed hf' (disjoint_right.mp hab (hg.1.mapsTo hi))]
  · intro i hi
    simp [Perm.mul_apply,fixed hg' (disjoint_right.mp hbd (hh.1.mapsTo hi)),
      fixed hf' (disjoint_right.mp had (hh.1.mapsTo hi))]

theorem Layout.joins (L : Layout A B D) (i : ↥A) (j : ↥B) (p : ↥D) :
    (L.perm * swap i.val j.val * swap j.val p.val).IsCycleOn Set.univ := by
  have h := join L.first L.second i.property j.property (disjoint_right.mp L.ab j.property)
  have hp : p.val ∉ (↑A ∪ ↑B : Set (Fin m)) :=
    fun h => h.elim (disjoint_right.mp L.ad p.property) (disjoint_right.mp L.bd p.property)
  have he : (↑A ∪ ↑B ∪ ↑D : Set (Fin m)) = Set.univ := by
    rw [← coe_union,← coe_union,L.cover,coe_univ]
  have hd : (L.perm * swap i.val j.val).IsCycleOn D := by
    apply cycle_congr L.third
    intro x hx
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne]
    · intro he
      exact disjoint_right.mp L.ad hx (he.symm ▸ i.property)
    · intro he
      exact disjoint_right.mp L.bd hx (he.symm ▸ j.property)
  rw [← he]
  exact join h hd (Or.inr j.property) p.property hp

end QGCT.Quantum.Pivot
