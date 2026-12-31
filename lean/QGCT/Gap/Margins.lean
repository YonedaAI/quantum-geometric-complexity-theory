module

public import QGCT.Gap.BackgroundPrice

/-!
# Individual charges for any fixed family of outputs

Add outputs in any order and assign the increment in price
to the newly inserted output. Submodularity bounds the sum
of these individual charges on every subfamily. Subtracting
a given cost per output and clipping at zero preserves the
corresponding bounds on suitable smaller subfamilies.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Margins

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {α : Type} {A F G : Finset α} {v : α → BooleanFunction n}

def bundle (v : α → BooleanFunction n) (F : Finset α) : Pool n := v '' (F : Set α)

theorem bundle_mono (v : α → BooleanFunction n) : Monotone (bundle v) :=
  fun _ _ he => Set.image_mono he

theorem bundle_insert (v : α → BooleanFunction n) (F : Finset α) (t : α) :
    bundle v (insert t F) = insert (v t) (bundle v F) := by simp [bundle]

theorem diminish (p : SubmodPrice n b) (hs : S ⊆ T) (f : BooleanFunction n) :
    p.value (insert f T) - p.value T ≤ p.value (insert f S) - p.value S := by
  have hu : insert f S ∪ T = insert f T := by rw [Set.insert_union,Set.union_eq_self_of_subset_left hs]
  have hi : S ⊆ insert f S ∩ T := Set.subset_inter (Set.subset_insert _ _) hs
  have hh := p.submod (insert f S) T
  rw [hu] at hh
  have := p.mono hi
  omega

def Fits (p : SubmodPrice n b) (v : α → BooleanFunction n) (F : Finset α) (d : α → ℕ) :=
  ∀ A ⊆ F, ∑ i ∈ A, d i ≤ p.value (bundle v A)

theorem increments (p : SubmodPrice n b) (v : α → BooleanFunction n) (F : Finset α) :
    ∃ d, Fits p v F d ∧ (∑ i ∈ F, d i) = p.value (bundle v F) := by
  induction F using Finset.induction_on with
  | empty =>
    have he : p.value ∅ = 0 := Nat.eq_zero_of_le_zero
      ((p.mono (Set.empty_subset (inputs n))).trans p.free.le)
    exact ⟨fun _ => 0,fun _ _ => by simp,by simp [bundle,he]⟩
  | @insert t F ht ih =>
    obtain ⟨d,hd,he⟩ := ih
    let c := p.value (insert (v t) (bundle v F)) - p.value (bundle v F)
    let w := Function.update d t c
    have hs (A : Finset α) (ha : t ∉ A) : ∑ i ∈ A, w i = ∑ i ∈ A, d i :=
      sum_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hu (A : Finset α) (ha : t ∉ A) : ∑ i ∈ insert t A, w i = c + ∑ i ∈ A, d i := by
      rw [sum_insert ha,hs A ha]
      simp [w]
    refine ⟨w,?_,?_⟩
    · intro A ha
      by_cases h : t ∈ A
      · have hh : A.erase t ⊆ F := by
          intro i hi
          obtain ⟨hn,hi⟩ := mem_erase.mp hi
          exact (mem_insert.mp (ha hi)).resolve_left hn
        have hv := diminish p (bundle_mono v hh) (v t)
        have hg := hd _ hh
        have hm := p.mono (Set.subset_insert (v t) (bundle v (A.erase t)))
        have hx : ∑ i ∈ insert t (A.erase t), w i ≤ p.value (bundle v (insert t (A.erase t))) := by
          rw [hu _ (notMem_erase _ _),bundle_insert]
          unfold c
          omega
        rwa [insert_erase h] at hx
      rw [hs A h]
      exact hd A fun i hi => (mem_insert.mp (ha hi)).resolve_left (by rintro rfl; contradiction)
    rw [hu F ht,he,bundle_insert]
    exact Nat.sub_add_cancel (p.mono (Set.subset_insert _ _))

theorem clip (p : SubmodPrice n b) (v : α → BooleanFunction n)
    (F : Finset α) (c : α → ℕ) :
    ∃ w : α → ℕ, p.value (bundle v F) ≤ (∑ i ∈ F, c i) + ∑ i ∈ F, w i ∧
      ∀ G ⊆ F, ∃ A ⊆ G, (∑ i ∈ G, w i) + ∑ i ∈ A, c i ≤ p.value (bundle v A) := by
  obtain ⟨d,hd,he⟩ := increments p v F
  let w := fun i => d i - c i
  refine ⟨w,?_,?_⟩
  · rw [← he,← sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold w; omega
  intro G hG
  let A := G.filter fun i => c i < d i
  have ha : A ⊆ G := filter_subset _ _
  refine ⟨A,ha,le_trans ?_ (hd A (ha.trans hG))⟩
  have hu : ∑ i ∈ A, w i = ∑ i ∈ G, w i := by
    refine sum_subset ha fun i hi hn => ?_
    have : ¬c i < d i := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    exact Nat.sub_eq_zero_of_le (le_of_not_gt this)
  rw [← hu,← sum_add_distrib]
  exact sum_le_sum fun i hi => (Nat.sub_add_cancel (mem_filter.mp hi).2.le).le

end QGCT.Gap.Library.Margins
