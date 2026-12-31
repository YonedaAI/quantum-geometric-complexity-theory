module

public import QGCT.Gap.ColorHeight

/-!
# No unused inputs in the graph construction

A support bit or marker is witnessed by deleting it from its
trigger. Both private tail bits are witnessed on their path. The
control bit is witnessed at an endpoint of one path using a
second vertex to stay in the central band.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

def Covered : Prop := ∀ i, ∃ v, i ∈ M.support v

theorem sensitive_trigger (v : V) (i : Fin (arity V I)) (hi : M.block v false false i = true) :
    ∃ x, M.target (Function.update x i (!(x i))) ≠ M.target x := by
  let b := M.block v false false
  let z := Function.update b i false
  have he : z ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [z]
    simp [z,hj]
  have ht : M.small z := ⟨v,he.trans (M.path v).bc⟩
  have hu : M.event Set.univ z = false := by
    simp only [event,decide_eq_false_iff_not]
    rintro ⟨w,_,hw⟩
    have hh : w = v := M.block_tag (hw.trans he)
    subst w
    have hg := Bool.le_iff_imp.mp (hw i) hi
    simp [z] at hg
  refine ⟨b,?_⟩
  have hb : b i = true := hi
  rw [hb,Bool.not_true]
  change M.target z ≠ M.target (M.path v).b
  rw [M.target_low ht,hu,(M.alternates v).2.1]
  simp

theorem tail₁ (v : V) :
    ∃ x, let i := idx (some (.inr (.inr (.inl v))) : Index V I)
         M.target (Function.update x i (!(x i))) ≠ M.target x := by
  let i := idx (some (.inr (.inr (.inl v))) : Index V I)
  have he : Function.update (M.block v false false) i (!(M.block v false false i)) =
      M.block v true false := by
    funext j
    obtain ⟨j,rfl⟩ := idx.surjective j
    rcases j with _ | (a | w | w | w)
    all_goals simp [Function.update,i,atom]
  refine ⟨M.block v false false,?_⟩
  dsimp only
  rw [he]
  change M.target (M.path v).c ≠ M.target (M.path v).b
  rw [(M.alternates v).2.2.1,(M.alternates v).2.1]
  decide

theorem tail₂ (v : V) :
    ∃ x, let i := idx (some (.inr (.inr (.inr v))) : Index V I)
         M.target (Function.update x i (!(x i))) ≠ M.target x := by
  let i := idx (some (.inr (.inr (.inr v))) : Index V I)
  have he : Function.update (M.block v true false) i (!(M.block v true false i)) =
      M.block v true true := by
    funext j
    obtain ⟨j,rfl⟩ := idx.surjective j
    rcases j with _ | (a | w | w | w)
    all_goals simp [Function.update,i,atom]
  refine ⟨M.block v true false,?_⟩
  dsimp only
  rw [he]
  change M.target (M.path v).d ≠ M.target (M.path v).c
  rw [(M.alternates v).2.2.2,(M.alternates v).2.2.1]
  decide

theorem small_no_tail (h : M.small x) (v : V) :
    x (idx (some (.inr (.inr (.inr v))))) = false := by
  obtain ⟨w,hw⟩ := h
  have hh := hw (idx (some (.inr (.inr (.inr v)))))
  simpa [atom,Bool.le_iff_imp] using hh

theorem essential (hc : M.Covered) (h : G u v) : FourCube.UsesEveryBit M.target := by
  intro i
  obtain ⟨i,rfl⟩ := idx.surjective i
  rcases i with _ | (a | w | w | w)
  · have hne : u ≠ v := by
      rintro rfl
      obtain ⟨j,hj⟩ := M.inhabited u
      exact Set.disjoint_left.mp ((M.conflict _ _).mp h) hj hj
    let z := Function.update (M.path u).d (idx none) true
    have ht : control z = true := by simp [control,z]
    have hh : ¬M.small z := fun hz => Bool.false_ne_true ((M.small_control hz).symm.trans ht)
    have hu : ¬M.small (mirror z) := by
      intro hz
      have he := M.small_no_tail hz v
      simp [mirror,z,path,atom,hne.symm] at he
    refine ⟨(M.path u).d,?_⟩
    rw [show (M.path u).d (idx none) = false by simp [path,atom],Bool.not_false]
    change M.target z ≠ M.target (M.path u).d
    rw [M.target_mid hh hu,ht,(M.alternates u).2.2.2]
    decide
  · obtain ⟨w,hw⟩ := hc a
    exact M.sensitive_trigger w _ (by simp [atom,hw])
  · exact M.sensitive_trigger w _ (by simp [atom])
  · exact M.tail₁ w
  exact M.tail₂ w

end Model

end QGCT.Gap.Slices.Colors
