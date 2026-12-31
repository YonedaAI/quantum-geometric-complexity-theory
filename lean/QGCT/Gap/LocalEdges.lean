module

public import QGCT.Gap.SupportLive

/-!
# Coverage on the star of one input row

At a fixed word x give each wire its incident set of sensitive
coordinates. Two facts matter. A binary gate can merge at most
two incident sets. A genuinely new merger also requires both
parents to be locally sensitive and neither to force the gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n : ℕ} {x : BitString n} {f g : BooleanFunction n} {i : Fin n} {S : Pool n}

def flipAt (x : BitString n) (i : Fin n) : BitString n :=
  Function.update x i (!(x i))

def changes (x : BitString n) (f : BooleanFunction n) (i : Fin n) : Prop :=
  f (flipAt x i) ≠ f x

def ready (a : Bool) (f : BooleanFunction n) (x : BitString n) : Prop :=
  f x ≠ a ∧ ∃ i, changes x f i

def star (x : BitString n) (f : BooleanFunction n) : BooleanFunction n :=
  fun y => decide (∃ i, changes x f i ∧ y i = true)

def localCount (x : BitString n) (S : Pool n) := (covered (star x '' S)).card

theorem uses_star : Uses (star x f) i ↔ changes x f i := by
  constructor
  · rintro ⟨y,hy⟩
    by_contra he
    apply hy
    apply Bool.eq_iff_iff.mpr
    simp only [star,decide_eq_true_eq]
    apply exists_congr
    intro j
    by_cases hj : j = i
    · simp [hj,he]
    simp [Function.update_of_ne hj]
  intro h
  let y : BitString n := fun _ => false
  refine ⟨y,?_⟩
  have hu : star x f y = false := by simp [star,y]
  have hv : star x f (flipAt y i) = true :=
    decide_eq_true_iff.mpr ⟨i,h,by simp [flipAt,y]⟩
  exact fun hh => (by decide : true ≠ false) (hv.symm.trans (hh.trans hu))

theorem local_mono (x : BitString n) : Monotone (localCount x) :=
  fun _ _ h => card_le_card (covered_mono (Set.image_mono h))

theorem local_submod (x : BitString n) (S T : Pool n) :
    localCount x (S ∪ T) + localCount x (S ∩ T) ≤ localCount x S + localCount x T := by
  have hh : star x '' (S ∩ T) ⊆ star x '' S ∩ star x '' T :=
    Set.subset_inter (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_right)
  unfold localCount
  rw [Set.image_union]
  exact (Nat.add_le_add_left (card_le_card (covered_mono hh)) _).trans (covered_submod _ _)

@[simp] theorem local_free (x : BitString n) : localCount x (inputs n) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,hu,i,hi,hv⟩ := mem_covered.mp hj
  have h₁ : a = i := input_coord ⟨x,uses_star.mp hv⟩
  have h₂ : a = j := input_coord ⟨x,uses_star.mp hu⟩
  exact hi.ne (h₁.symm.trans h₂)

theorem local_const (x : BitString n) (S : Pool n) (a : Bool) :
    localCount x (insert (fun _ => a) S) ≤ localCount x S := by
  have he : star x (fun _ => a) = (fun _ => false) := by
    funext y
    simp [star,changes]
  rw [localCount,Set.image_insert_eq,he]
  exact constant_step _ _

theorem local_unary (x : BitString n) (hf : f ∈ S)
    (h : ∀ i, changes x g i → changes x f i) :
    localCount x (insert g S) ≤ localCount x S := by
  rw [localCount,Set.image_insert_eq]
  exact unary_step (Set.mem_image_of_mem _ hf) fun i hi => uses_star.mpr (h i (uses_star.mp hi))

theorem local_neg (x : BitString n) (hf : f ∈ S) :
    localCount x (insert (fun y => !(f y)) S) ≤ localCount x S :=
  local_unary x hf (fun _ hi he => hi (congrArg Bool.not he))

structure Merge where
  op : Bool → Bool → Bool
  stuck : Bool
  left : ∀ a, op stuck a = stuck
  right : ∀ a, op a stuck = stuck

namespace Merge

def meet : Merge := ⟨Bool.and,false,fun _ => rfl,fun a => by cases a <;> rfl⟩
def join : Merge := ⟨Bool.or,true,fun _ => rfl,fun a => by cases a <;> rfl⟩

variable (M : Merge)

def gate (f g : BooleanFunction n) : BooleanFunction n := fun x => M.op (f x) (g x)

theorem changes_parent (h : changes x (M.gate f g) i) : changes x f i ∨ changes x g i := by
  by_contra! he
  exact h (congrArg₂ M.op (not_ne_iff.mp he.1) (not_ne_iff.mp he.2))

theorem need_left (h : changes x (M.gate f g) i) (he : ¬ready M.stuck f x) :
    changes x g i ∨ f x = M.stuck := by
  rcases M.changes_parent h with hf | hg
  · exact Or.inr (by_contra fun hv => he ⟨hv,i,hf⟩)
  exact Or.inl hg

theorem local_step (x : BitString n) (hf : f ∈ S) (hg : g ∈ S) :
    localCount x (insert (M.gate f g) S) ≤ localCount x S +
      (if ready M.stuck f x ∧ ready M.stuck g x then 1 else 0) := by
  split
  · rw [localCount,Set.image_insert_eq]
    refine binary_step (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg) ?_
    intro i h
    rw [uses_star,uses_star]
    exact M.changes_parent (uses_star.mp h)
  rename_i he
  rw [add_zero]
  by_cases hl : f x = M.stuck
  · apply local_unary x hf
    intro i h hh
    apply h
    simp [gate,hh,hl,M.left]
  by_cases hr : g x = M.stuck
  · apply local_unary x hg
    intro i h hh
    apply h
    simp [gate,hh,hr,M.right]
  by_cases hf' : ready M.stuck f x
  · apply local_unary x hf
    intro i h
    exact (M.changes_parent h).resolve_right fun hg' => he ⟨hf',hr,i,hg'⟩
  exact local_unary x hg fun i h => (M.need_left h hf').resolve_right hl

end Merge

end QGCT.Gap.Slices.LocalCoverage
