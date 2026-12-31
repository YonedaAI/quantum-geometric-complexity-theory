module

public import QGCT.Gap.Ladder

/-!
# A sharp recurrence for ladder multicovers

At one step let t count the old pairs and w the rest. If b is the
multiplicity of the old boundary, and X,Y are the two new multiplicities,
then w ≥ N+X, w ≥ N+Y and b+X+Y ≥ N. The stronger induction invariant
charges any excess at the new boundary to the total excess cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k N : ℕ} {F : Family n} {D : Pair n} {u : Pairs n}

namespace Gadget

variable (g : Gadget n)

def crop (u : Pairs n) := u.filter g.Old

theorem crop_card (u : Pairs n) : (g.crop u).card = u.countP g.Old :=
  (Multiset.countP_eq_card_filter _ _).symm

theorem crop_covers (hf : g.Fresh F) (hu : Covers (g.attach F) N u) :
    Covers F N (g.crop u) := by
  intro T ht
  have he : multiplicity T (g.crop u) = multiplicity T u := by
    rw [← sum_count_eligible,← sum_count_eligible]
    apply sum_congr rfl
    intro P hp
    have hs := mem_eligible.mp hp
    have ho : g.Old P := ⟨fun h => (hf T ht).1 (hs h),fun h => (hf T ht).2 (hs h)⟩
    rw [crop,Multiset.count_filter,ite_eq_left ho]
  rw [he]
  exact hu T (by simp [attach,ht])

theorem crop_A (u : Pairs n) :
    multiplicity g.A u = u.count g.X + u.count g.Y + (g.crop u).count g.start := by
  have hx : g.X ≠ g.start := fun he => g.not_old_X (he.symm ▸ g.old_start)
  have hy : g.Y ≠ g.start := fun he => g.not_old_Y (he.symm ▸ g.old_start)
  have he : eligible g.A = {g.X,g.Y,g.start} := by
    ext P
    rw [mem_eligible,mem_insert,mem_insert,mem_singleton]
    refine ⟨g.hit_A,?_⟩
    rintro (rfl | rfl | rfl)
    · exact g.X_A
    · exact g.Y_A
    exact g.start_A
  rw [← sum_count_eligible,he,sum_insert (by simp [g.X_ne_Y,hx]),sum_pair hy,
    crop,Multiset.count_filter,ite_eq_left g.old_start,add_assoc]

theorem crop_bound (u : Pairs n) (D : Pair n) (T : Triple n)
    (hd : ¬g.Old D) (hn : ¬Hit T D) (h : ∀ {P}, Hit T P → ¬g.Old P) :
    multiplicity T u + u.count D + (g.crop u).card ≤ u.card := by
  rw [g.crop_card,multiplicity]
  induction u using Multiset.induction_on with
  | empty => simp
  | cons P u ih =>
    rw [Multiset.card_cons,Multiset.countP_cons,Multiset.countP_cons,Multiset.count_cons]
    by_cases he : D = P
    · subst P
      simp [hn,hd]
      omega
    rw [ite_eq_right he]
    by_cases hp : Hit T P
    · rw [ite_eq_left hp,ite_eq_right (h hp)]
      omega
    rw [ite_eq_right hp]
    split_ifs <;> omega

theorem crop_B (u : Pairs n) :
    multiplicity g.B u + u.count g.Y + (g.crop u).card ≤ u.card :=
  g.crop_bound u _ _ g.not_old_Y g.Y_not_B g.hit_B

theorem crop_C (u : Pairs n) :
    multiplicity g.C u + u.count g.X + (g.crop u).card ≤ u.card :=
  g.crop_bound u _ _ g.not_old_X g.X_not_C g.hit_C

end Gadget

def rootCount (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (N - rootCount N k + 1) / 2

def pairBudget (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pairBudget N k + N + rootCount N (k+1)

theorem rootCount_le (N k : ℕ) : rootCount N k ≤ N := by
  cases k <;> rw [rootCount] <;> omega

theorem Ladder.lower (h : Ladder k F D) (hu : Covers F N u) :
    pairBudget N k ≤ u.card ∧ pairBudget N k + u.count D ≤ u.card + rootCount N k := by
  induction h generalizing u with
  | base D =>
    rw [pairBudget,rootCount]
    exact ⟨Nat.zero_le _,by simpa using Multiset.count_le_card D u⟩
  | @step k F g _ hf ih =>
    have ⟨h₁,h₂⟩ := ih (g.crop_covers hf hu)
    have ha := hu g.A (by simp [Gadget.attach])
    have hb := hu g.B (by simp [Gadget.attach])
    have hc := hu g.C (by simp [Gadget.attach])
    rw [g.crop_A] at ha
    have he := g.crop_B u
    have hd := g.crop_C u
    rw [pairBudget,rootCount]
    omega

end QGCT.Gap.Cover
