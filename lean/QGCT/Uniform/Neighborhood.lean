module

public import QGCT.Uniform.Noncomputable

/-!
# Bounded neighborhoods and exponential-time colors

Allow any fixed finite family of computable maps on words. At every
fixed radius some exponential-time color has infinitely many words
whose entire forward neighborhood misses that color. No uniform time
bound on the maps is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM Set

namespace QGCT.Uniform.Local

variable {I : Type} (p : I → Word → Word)

theorem union_decidable [Finite I] {B : I → Set Word} (h : ∀ i, IsDecidable (B i) encBits) :
    IsDecidable (⋃ i, B i) encBits := by
  classical
  suffices ∀ S : Set I, S.Finite → IsDecidable (⋃ i ∈ S, B i) encBits by
    simpa using this univ finite_univ
  intro S hs
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact isDecidable_of_mem_P empty_mem_P
  | @insert i S _ _ ih =>
    rw [biUnion_insert]
    exact (h i).union ih

def grow (A : Set Word) : ℕ → Set Word
  | 0 => A
  | n+1 => grow A n ∪ ⋃ i, p i ⁻¹' grow A n

variable {A : Set Word} {k : ℕ}

theorem grows (n : ℕ) : grow p A n ⊆ grow p A (n+1) := fun _ h =>
  by rw [grow]; exact Or.inl h

theorem contains (n : ℕ) : A ⊆ grow p A n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans (grows p n)

theorem grow_decidable [Finite I] (hp : ∀ i, IsComputable (p i) encBits encBits)
    (ha : IsDecidable A encBits) (n : ℕ) : IsDecidable (grow p A n) encBits := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [grow]
    exact ih.union (union_decidable fun i => decidable_preimage ih (hp i))

theorem labels [Fintype I] (k : ℕ) :
    ∃ (J : Type) (inst : Fintype J) (w : J → Word → Word),
      @Fintype.card J inst = (Fintype.card I + 1)^k ∧
      ∀ A x, x ∈ grow p A k ↔ ∃ j, w j x ∈ A := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ x => x,by simp,?_⟩
    simp [grow]
  | succ k ih =>
    obtain ⟨J,hJ,w,hc,hw⟩ := ih
    let v : Option I × J → Word → Word := fun a x => w a.2 (a.1.elim x fun i => p i x)
    refine ⟨Option I × J,inferInstance,v,by simp [hc,pow_succ'],?_⟩
    intro A x
    rw [grow]
    constructor
    · intro h
      rcases h with h|h
      · obtain ⟨j,hj⟩ := (hw A x).mp h
        exact ⟨(none,j),hj⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨j,hj⟩ := (hw A (p i x)).mp hi
      exact ⟨(some i,j),hj⟩
    rintro ⟨⟨_|i,j⟩,hj⟩
    · exact Or.inl ((hw A x).mpr ⟨j,hj⟩)
    exact Or.inr (mem_iUnion.mpr ⟨i,(hw A _).mpr ⟨j,hj⟩⟩)

theorem escape [Fintype I] (k : ℕ) {m : ℕ} (hm : (Fintype.card I+1)^k < m) :
    ∃ i : Fin m, ((grow p (Palette.cell m i) k)ᶜ : Set Word).Infinite := by
  classical
  obtain ⟨J,hJ,w,hc,hw⟩ := labels p k
  by_contra! h
  apply (Set.infinite_univ (α := Word))
  apply (Set.finite_iUnion h).subset
  intro x _
  obtain ⟨i,hi⟩ := missing_color (hc.trans_lt hm) (fun j => w j x)
  exact mem_iUnion.mpr ⟨i,fun h' => by
    obtain ⟨j,hj⟩ := (hw _ _).mp h'
    exact hi j hj⟩

end QGCT.Uniform.Local
