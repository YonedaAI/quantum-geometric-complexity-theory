module

public import QGCT.Quantum.ScopeBuild

/-!
# The total leaf charge in a collection of trees

A weighted tally at roots is bounded by the external slots supplying
the trees, plus the marked leaves. This accounts for gates used several
times, and also bounds the number of raw labels at an individual root.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {T : Finset (Fin C.size)}

lemma closed_bill (ht : Z.Closed T) (w : Wire n C.size → ℕ) :
    bill (T ∩ Z.roots) Z.tree w ≤ bill (T ∩ M.read.marked) Z.tree w +
      (∑ i, degree C (T \ M.read.marked) (.input i) * w (.input i)) +
      ∑ g ∈ Z.roots, degree C (T \ M.read.marked) (.gate g) * w (.gate g) := by
  let v := fun p => (Z.below p).tally w
  have h : bill (T \ M.read.marked) Z.tree w ≤ flow C (T \ M.read.marked) v :=
    sum_le_sum fun _ hg => Z.tree_tally (mem_sdiff.mp hg).2 w
  have hv (i : Fin n) : v (.input i) = w (.input i) := by
    simp [v,below]
  have hi : (∑ g ∈ T \ Z.roots, v (.gate g)) = bill (T \ Z.roots) Z.tree w :=
    sum_congr rfl fun _ hg => by simp [v,Z.below_inside (mem_sdiff.mp hg).2]
  have hr : (∑ g ∈ Z.roots, degree C (T \ M.read.marked) (.gate g) * v (.gate g)) =
      ∑ g ∈ Z.roots, degree C (T \ M.read.marked) (.gate g) * w (.gate g) :=
    sum_congr rfl fun _ hg => by simp [v,Z.below_root hg]
  rw [Z.closed_flow ht,hi,hr] at h
  simp only [hv] at h
  have hb (D) : bill (T ∩ D) Z.tree w + bill (T \ D) Z.tree w = bill T Z.tree w :=
    sum_inter_add_sum_sdiff _ _ _
  have := hb Z.roots
  have := hb M.read.marked
  omega

lemma retained_bill (w : Wire n C.size → ℕ) :
    bill Z.roots Z.tree w ≤ bill M.read.marked Z.tree w +
      (∑ i, degree C Z.ordinary (.input i) * w (.input i)) +
      ∑ g ∈ Z.roots, degree C Z.ordinary (.gate g) * w (.gate g) := by
  have h := Z.closed_bill Z.retained_closed w
  rw [inter_eq_right.mpr (show Z.roots ⊆ Z.retained from fun _ hg => Z.root_mem hg)] at h
  unfold ordinary
  exact h.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (sum_le_sum_of_subset inter_subset_right) _) _)

lemma marker_bill (w : Wire n C.size → ℕ) (b : ℕ)
    (h : ∀ i : ↥M.S, w (.input i.val) = b) :
    bill M.read.marked Z.tree w = M.S.card * b := by
  rw [bill,← M.marked_card,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  rw [Z.tree_marker,Term.tally_atom,h]

lemma mask_bill : bill Z.roots Z.tree (weight M.S) ≤ M.S.card := by
  have h := Z.retained_bill (weight M.S)
  rw [Z.marker_bill _ 1 (fun i => by simp [weight,i.property])] at h
  have hz (i : Fin n) : degree C Z.ordinary (.input i) * weight M.S (.input i : Wire n C.size) = 0 := by
    by_cases hi : i ∈ M.S
    · have hd : degree C Z.ordinary (.input i) = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hp
        obtain ⟨p,hp,he⟩ := (degree_pos _ _).mp hp
        exact M.unmarked_input (mem_sdiff.mp hp).2 he hi
      rw [hd,zero_mul]
    simp [weight,hi]
  rw [sum_eq_zero (fun i _ => hz i)] at h
  simpa [weight] using h

lemma input_bill : bill Z.roots Z.tree (weight M.Sᶜ) ≤ Z.intake := by
  have h := Z.retained_bill (weight M.Sᶜ)
  rw [Z.marker_bill _ 0 (fun i => by simp [weight,i.property])] at h
  simp [weight] at h
  exact h.trans (sum_le_sum (fun _ _ => by split <;> simp))

lemma boundary_bill : bill Z.roots Z.tree boundary ≤ Z.excess + Z.roots.card := by
  have h := Z.retained_bill boundary
  rw [Z.marker_bill _ 0 (fun _ => rfl)] at h
  simp [boundary] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ g ∈ Z.roots, (Z.demand g - 1 + 1) := by
      refine sum_le_sum (fun g _ => ?_)
      unfold demand
      omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      simpa [excess] using Nat.add_le_add_right
        (sum_le_sum_of_subset (f:=fun g => Z.demand g - 1) (subset_univ Z.roots)) Z.roots.card

lemma tree_size {r : Fin C.size} (hr : r ∈ Z.roots) :
    (Z.tree r).tally (weight univ) ≤ 4*k+2 := by
  have h := Z.closed_bill (Z.bucket_closed r) (weight univ)
  have he : Z.bucket r ∩ Z.roots = {r} := by
    ext g
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hg,hg'⟩
      exact (Z.owner_root hg').symm.trans (mem_filter.mp hg).2
    rintro rfl
    exact ⟨Z.self_bucket hr,hr⟩
  have hm : bill (Z.bucket r ∩ M.read.marked) Z.tree (weight univ) =
      (Z.bucket r ∩ M.read.marked).card := by
    rw [bill,card_eq_sum_ones]
    refine sum_congr rfl fun g hg => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hg).2
    simp [Z.tree_marker,weight]
  rw [he,hm] at h
  simp [bill,weight] at h
  have := Z.bucket_size hr
  have := card_sdiff_add_card_inter (Z.bucket r) M.read.marked
  have := slot_count C (Z.bucket r \ M.read.marked)
  omega

end QGCT.Quantum.Scope.Masking.Anchors
