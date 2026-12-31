module

public import QGCT.Gap.ColorSelect

/-!
# One pool per color at cost two

The common pool stores three wires and the projections. Add a
key for each vertex of the color. The band index plus the selector
bit is a descent rank bounded by three for every stable color.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

def base := inputs (arity V I) ∪ ({M.side,M.dataWire,M.pivot} : Pool _)
def state (A : Set V) : Pool (arity V I) := M.base ∪ M.key '' A

variable {A : Set V} {f : BooleanFunction (arity V I)}

theorem state_dual (A : Set V) : DualPool (M.state A) := by
  rintro f ((h | h) | ⟨v,_,rfl⟩)
  · exact dual_inputs _ _ h
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl <;> exact M.extend_dual _
  exact M.extend_dual _

theorem middle (hx : ¬M.small x) (hu : ¬M.small (mirror x)) :
    M.extend f x = control x := by simp [extend,hx,hu]

theorem side_low (hx : M.small x) : M.side x = true := by simp [side,extend,hx]

theorem side_high (hx : M.small (mirror x)) : M.side x = false := by
  have hh := M.small_disjoint hx
  rw [mirror_mirror] at hh
  simp [side,extend,hx,hh]

theorem side_equal (h : x ≤ y) (he : M.band x = M.band y) :
    M.side x = true → M.side y = true := by
  have hc : control x = true → control y = true := Bool.le_iff_imp.mp (h _)
  unfold band at he
  unfold side extend
  split_ifs at * <;> first | exact id | exact hc | omega

theorem across (hd : SelfDual f)
    (hc : ∀ x, ¬M.small x → ¬M.small (mirror x) → f x = control x)
    (h : x ≤ y) (hs : M.side x = true → M.side y = true)
    (hl : M.small x → M.small y → f x = true → f y = true)
    (hu : M.small (mirror y) → M.small (mirror x) →
      f (mirror y) = true → f (mirror x) = true) :
    f x = true → f y = true := by
  by_cases hy : M.small y
  · exact hl (M.small_mono h hy) hy
  by_cases hx : M.small (mirror x)
  · have hh := hu (M.small_mono (mirror_le h) hx) hx
    rw [hd y,hd x] at hh
    simp only [Bool.not_eq_true'] at hh
    exact fun a => Bool.eq_true_of_not_eq_false fun b => Bool.false_ne_true ((hh b).symm.trans a)
  intro ht
  have hh : M.side x = true := by
    by_cases he : M.small x
    · exact M.side_low he
    rw [side,M.middle he hx,← hc _ he hx]
    exact ht
  have he : ¬M.small (mirror y) :=
    fun hy' => Bool.false_ne_true ((M.side_high hy').symm.trans (hs hh))
  rw [hc _ hy he,← M.middle (f := fun _ => true) hy he]
  exact hs hh

theorem extend_mono (hf : Monotone f) (h : x ≤ y) (he : M.band x = M.band y) :
    M.extend f x = true → M.extend f y = true := by
  apply M.across (M.extend_dual _) (fun _ => M.middle) h (M.side_equal h he)
  · intro hx hy
    simpa only [extend,hx,hy,ite_true] using Bool.le_iff_imp.mp (hf h)
  intro hy hx
  simpa only [extend,hx,hy,ite_true] using Bool.le_iff_imp.mp (hf (mirror_le h))

theorem rank_fits (hs : Stable G A) : RankFits (M.rank A) (M.state A) := by
  intro x y h he
  obtain ⟨hb,hu⟩ := M.rank_eq h he
  rintro _ ((⟨i,rfl⟩ | ht) | ⟨v,hv,rfl⟩)
  · exact Bool.le_iff_imp.mp (h i)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact M.side_equal h hb
    · exact M.extend_mono rest_mono h hb
    exact M.extend_mono (M.event_mono _) h hb
  apply M.across (M.extend_dual _) (fun _ => M.middle) h (M.side_equal h hb)
  · exact fun hx hy => M.key_low h hx hy hu hv
  intro hy hx
  have hw : M.select A (mirror y) = M.select A (mirror x) := by
    rw [M.select_dual hs y,M.select_dual hs x,hu]
  exact M.key_low (mirror_le h) hy hx hw hv

theorem cost_two (hs : Stable G A) : profileCost 2 (M.state A) ≤ 2 := by
  rw [dual_exact (M.state_dual A),inversions,Nat.clog_le_iff_le_pow (by decide)]
  have hr : IsDescentRank id (panel (M.state A)) (M.rank A) :=
    ⟨fun _ _ h => M.rank_mono A h,fun _ _ h he => panel_le.mpr (M.rank_fits hs _ _ h he)⟩
  have := decrease_le_of_descentRank hr (M.rank_le A)
  omega

end Model

end QGCT.Gap.Slices.Colors
