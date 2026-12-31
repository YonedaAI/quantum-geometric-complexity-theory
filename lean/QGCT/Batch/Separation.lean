module

public import QGCT.Batch.Residual

/-!
# Sequentially separated producer conflicts

A costly internal conflict can cease to be costly once other outputs
have been computed. We select only conflicts that stay costly after all
earlier selected functions are supplied. The selection stops as soon as
the target itself can be afforded. At each stage the additional support
has size at most the gate budget times the observed average batch cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d N c w : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n}
  {E S T U V X Y : Pool n}

theorem Within.context (h : Within E S x d) (hs : S ⊆ T) : Within E T x d := by
  obtain ⟨W, hw, hu⟩ := h
  exact ⟨_, hw, hu.context hs⟩

/-- Charging for the earlier work permits all its consequences to be
supplied as additional operands at zero cost. -/
theorem Within.substitute (h : Within E (X ∪ S) x d) (he : E ⊆ U)
    (hx : ∀ y ∈ X, Derives ∅ U y) : Within U S x d := by
  obtain ⟨W, hw, hu⟩ := h
  have hl : (W ∪ U) \ U ⊆ W \ E := by
    rintro y ⟨hy, hn⟩
    exact ⟨hy.resolve_right hn, fun hv => hn (he hv)⟩
  refine ⟨_, (Set.ncard_le_ncard hl).trans hw, hu.substitute Set.subset_union_left ?_⟩
  rintro y (hy | hy)
  · exact ((hx y hy).mono Set.subset_union_right).context (Set.empty_subset _)
  · exact Derives.given hy

/-- The internal conflicts left after discounting the shared support. -/
def conflicts (R : Rules (Pool n)) (t : BooleanFunction n) (E : Pool n) (d : ℕ) : Pool n :=
  {x | x ≠ t ∧ ¬ Within E (common R x) x d}

theorem conflicts_anti (he : E ⊆ U) : conflicts R t U d ⊆ conflicts R t E d :=
  fun _ hx => ⟨hx.1, fun h => hx.2 (h.mono he)⟩

theorem conflicts_empty : x ∈ conflicts R t ∅ d ↔ x ≠ t ∧ Conflict R x d := by
  simp only [conflicts, Set.mem_ofPred_eq, Within.empty]
  exact and_congr_right fun _ => ⟨conflict_of_expensive, Conflict.expensive⟩

/-- Every nonempty subfamily has a last member, still too costly given
the common context and all the other members of the subfamily. -/
def Separated (R : Rules (Pool n)) (t : BooleanFunction n) (E : Pool n) (d : ℕ)
    (X : Pool n) : Prop :=
  t ∉ X ∧ ∀ Y ⊆ X, Y.Nonempty →
    ∃ x ∈ Y, ¬ Within E ((Y \ {x}) ∪ common R x) x d

theorem Separated.subset (h : Separated R t E d X) : X ⊆ conflicts R t E d := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h.2 {x} (Set.singleton_subset_iff.mpr hx) (Set.singleton_nonempty _)
  obtain rfl : y = x := hy
  exact ⟨fun he => h.1 (he ▸ hx), fun hu => he (hu.context Set.subset_union_right)⟩

/-- The support `U` pays for the entire prefix `X`. Each extension takes
at most `w` further gate outputs. -/
inductive Chain (R : Rules (Pool n)) (t : BooleanFunction n) (E : Pool n) (d w : ℕ) :
    Pool n → Pool n → Prop where
  | nil : Chain R t E d w ∅ E
  | push {X U V : Pool n} {x : BooleanFunction n} (prev : Chain R t E d w X U) (hx : x ∈ conflicts R t U d)
      (he : U ⊆ V) (hv : V.ncard ≤ U.ncard + w) (hu : Derives ∅ V x) :
      Chain R t E d w (insert x X) V

/-- Abstract affordability condition for the residual coverage argument. -/
def Affordable (R : Rules (Pool n)) (t : BooleanFunction n) (d w : ℕ) : Prop :=
  ∀ E B : Pool n, t ∈ B → (∀ x ∉ B, Within E (common R x) x d) →
    ∃ x ∈ B, Within E ∅ x w

namespace Chain

theorem base (h : Chain R t E d w X U) : E ⊆ U := by
  induction h with
  | nil => exact Set.Subset.rfl
  | push _ _ he _ _ ih => exact ih.trans he

theorem derives (h : Chain R t E d w X U) : ∀ y ∈ X, Derives ∅ U y := by
  induction h with
  | nil => simp
  | push _ _ he _ hu ih =>
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hu
    · exact (ih _ hy).mono he

theorem fresh (h : Chain R t E d w X U) (hx : x ∈ conflicts R t U d) : x ∉ X := by
  intro hy
  exact hx.2 ⟨U, by simp, (h.derives _ hy).context (Set.empty_subset _)⟩

theorem size (h : Chain R t E d w X U) : U.ncard ≤ E.ncard + X.ncard * w := by
  induction h with
  | nil => simp
  | push hp hx _ hv _ ih =>
    rw [Set.ncard_insert_of_notMem (hp.fresh hx), Nat.add_mul, Nat.one_mul]
    omega

theorem separated (h : Chain R t E d w X U) : Separated R t E d X := by
  induction h with
  | nil => simp [Separated]
  | @push X U V x hp hx _ _ _ ih =>
    refine ⟨fun ht => ih.1 ((Set.mem_insert_iff.mp ht).resolve_left (Ne.symm hx.1)), ?_⟩
    intro Y hy hn
    by_cases hxy : x ∈ Y
    · refine ⟨x, hxy, fun hu => hx.2 (hu.substitute hp.base ?_)⟩
      intro y hm
      exact hp.derives y ((Set.mem_insert_iff.mp (hy hm.1)).resolve_left hm.2)
    · exact ih.2 Y (fun y hm => (Set.mem_insert_iff.mp (hy hm)).resolve_left
        (fun he => hxy (he ▸ hm))) hn

/-- Finish any prefix by strictly reducing the remaining conflicts.
No a priori bound on the number of pools or the number of moves occurs
in the induction measure. -/
theorem finish_of (ha : Affordable R t d w)
    {X U : Pool n} (h : Chain R t E d w X U) :
    ∃ Y V, Chain R t E d w Y V ∧ Within V ∅ t w := by
  by_cases ht : Within U ∅ t w
  · exact ⟨X, U, h, ht⟩
  let B := insert t (conflicts R t U d)
  have hm (x : BooleanFunction n) (hx : x ∉ B) : Within U (common R x) x d := by
    by_contra he
    exact hx (Set.mem_insert_of_mem _ ⟨fun eq => hx (eq.symm ▸ Set.mem_insert _ _), he⟩)
  obtain ⟨x, hx, he⟩ := ha U B (Set.mem_insert _ _) hm
  have hc := (Set.mem_insert_iff.mp hx).resolve_left (fun eq => ht (eq ▸ he))
  obtain ⟨V, hv, hl, hu⟩ := he.extend
  have hlt : (conflicts R t V d).ncard < (conflicts R t U d).ncard := by
    refine Set.ncard_lt_ncard ?_
    refine (Set.ssubset_iff_of_subset (conflicts_anti hv)).mpr ⟨x, hc, fun hx => ?_⟩
    exact hx.2 ⟨V, by simp, hu.context (Set.empty_subset _)⟩
  exact finish_of ha (h.push hc hv hl hu)
termination_by (conflicts R t U d).ncard

theorem finish (hd : 1 ≤ d) (hr : R ⊆ rules n) (hn : 0 < N)
    (u : Run R (N • {∅}) (N • {{t}}) c)
    {X U : Pool n} (h : Chain R t E d (d*c/N) X U) :
    ∃ Y V, Chain R t E d (d*c/N) Y V ∧ Within V ∅ t (d*c/N) :=
  h.finish_of fun _ _ ht hm => affordable_exception hd hr hn ht hm u

end Chain

end QGCT.Batch
