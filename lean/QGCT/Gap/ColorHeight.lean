module

public import QGCT.Gap.ColorExact

/-!
# The representation has fixed decrease four on every graph with an edge

A rank combining the bands and the two active indicators has
maximum four. A single color cannot cover both endpoints of an
edge, which excludes a smaller rank.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

def shape (x : BitString (arity V I)) :=
  M.band x + (M.event Set.univ x).toNat + (!(M.event Set.univ (mirror x))).toNat

theorem shape_le (x : BitString (arity V I)) : M.shape x ≤ 4 := by
  have := Bool.toNat_le (M.event Set.univ x)
  have := Bool.toNat_le (!(M.event Set.univ (mirror x)))
  unfold shape band
  split_ifs <;> omega

theorem shape_mono : Monotone M.shape := by
  intro x y h
  have hh := Bool.le_iff_imp.mp (M.event_mono Set.univ h)
  have hu := Bool.le_iff_imp.mp (M.event_mono Set.univ (mirror_le h))
  apply Nat.add_le_add (Nat.add_le_add (M.band_mono h) ?_)
  · cases hx : M.event Set.univ (mirror x) <;> cases hy : M.event Set.univ (mirror y) <;>
      simp [hx,hy] at hu ⊢
  cases hx : M.event Set.univ x <;> cases hy : M.event Set.univ y <;> simp [hx,hy] at hh ⊢

theorem shape_equal (h : x ≤ y) (he : M.shape x = M.shape y) :
    M.band x = M.band y ∧ M.event Set.univ x = M.event Set.univ y ∧
    M.event Set.univ (mirror x) = M.event Set.univ (mirror y) := by
  have hw := M.band_mono h
  have hh := Bool.le_iff_imp.mp (M.event_mono Set.univ h)
  have hu := Bool.le_iff_imp.mp (M.event_mono Set.univ (mirror_le h))
  unfold shape at he
  cases hx : M.event Set.univ x <;> cases hy : M.event Set.univ y <;>
    cases hx' : M.event Set.univ (mirror x) <;> cases hy' : M.event Set.univ (mirror y) <;>
    simp [hx,hy,hx',hy'] at hh hu he ⊢ <;> omega

theorem shape_upper : decrease (panel {M.target}) ≤ 4 := by
  apply decrease_le_of_descentRank (rank := M.shape) _ M.shape_le
  refine ⟨M.shape_mono,?_⟩
  intro x y h he
  change x ≤ y at h
  obtain ⟨hb,ha,hu⟩ := M.shape_equal h he
  apply panel_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  apply M.across M.target_dual (fun _ => M.target_mid) h (M.side_equal h hb)
  · exact fun hx hy => M.low_agree h hx hy (by rw [ha]; exact id)
  exact fun hy hx => M.low_agree (mirror_le h) hy hx (by rw [hu]; exact id)

theorem ordinary (h : G u v) : profileCost 2 {M.target} = 3 := by
  have : Nonempty V := ⟨u⟩
  have hd : DualPool {M.target} := by rintro _ ⟨⟩; exact M.target_dual
  have hh := M.shape_upper
  apply le_antisymm
  · rw [dual_exact hd,inversions,Nat.clog_le_iff_le_pow (by decide)]
    omega
  by_contra! ht
  rw [← invariant_one] at ht
  obtain ⟨A,ha,hs,hc⟩ := M.exact_cost.mp (show invariantCost 2 {M.target} 1 + 1 ≤ 3*1 by omega)
  obtain ⟨J,rfl⟩ := Multiset.card_eq_one.mp ha
  have he (w : V) : w ∈ J := by
    specialize hc w
    by_contra hn
    simp [present,hn] at hc
  exact valid_single.mp hs u (he u) v (he v) h

theorem height (h : G u v) : decrease (panel {M.target}) = 4 := by
  apply le_antisymm M.shape_upper
  have hd : DualPool {M.target} := by rintro _ ⟨⟩; exact M.target_dual
  by_contra! hh
  have ht : profileCost 2 {M.target} ≤ 2 := by
    rw [dual_exact hd,inversions,Nat.clog_le_iff_le_pow (by decide)]
    omega
  rw [M.ordinary h] at ht
  contradiction

end Model

end QGCT.Gap.Slices.Colors
