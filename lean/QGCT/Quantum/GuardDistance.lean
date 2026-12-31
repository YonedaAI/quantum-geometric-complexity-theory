module

public import QGCT.Quantum.GuardWalk

/-!
# The first cut reached by an unbranched walk

Each retained walk stops at the first root. The earlier gates
form a short line. Any ordinary edge leaving this line reaches
its endpoint or leaves the retained subgraph.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

def roots := Z.stops ∪ K.extra

lemma root_subset : K.roots ⊆ Z.retained := union_subset Z.stop_sub K.kept

lemma points_sub : Z.points ⊆ K.roots := fun _ h => mem_union_left _ (mem_union_left _ h)

lemma out_root : D.out ∈ K.roots := K.points_sub Z.output

def distance (g : Fin C.size) :=
  if h : g ∈ Z.retained then Nat.find (K.hits g h) else 0

def endpoint (g : Fin C.size) := Z.walk g (K.distance g)

def line (g : Fin C.size) := (range (K.distance g)).image (Z.walk g)

lemma endpoint_spec (hg : g ∈ Z.retained) :
    K.distance g < k*k ∧ K.endpoint g ∈ K.roots := by
  unfold endpoint
  rw [distance,dite_eq_left hg]
  exact Nat.find_spec (K.hits g hg)

lemma before {d : ℕ} (hg : g ∈ Z.retained) (hd : d < K.distance g) :
    Z.walk g d ∉ K.roots := by
  have hlt := (K.endpoint_spec hg).1
  rw [distance,dite_eq_left hg] at hd hlt
  exact fun h => Nat.find_min (K.hits g hg) hd ⟨hd.trans hlt,h⟩

lemma line_card (g : Fin C.size) : (K.line g).card ≤ k*k := by
  refine card_image_le.trans ?_
  rw [card_range]
  by_cases hg : g ∈ Z.retained
  · exact (K.endpoint_spec hg).1.le
  simp [distance,hg]

lemma line_info (h : t ∈ K.line g) :
    g ∈ Z.retained ∧ t ∈ Z.retained ∧ t ∉ K.roots := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  have hm := mem_range.mp hd
  have hg : g ∈ Z.retained := by
    by_contra hn
    simp [distance,hn] at hm
  exact ⟨hg,Z.walk_kept hg d,K.before hg hm⟩

lemma line_step (ht : t ∈ K.line g) (hs : R.step t h) (hh : h ∈ Z.retained) :
    h ∈ K.line g ∨ h = K.endpoint g := by
  obtain ⟨_,hrt,hn⟩ := K.line_info ht
  have he : h ∈ Z.nexts t := Z.mem_nexts.mpr ⟨hs,hh⟩
  rw [Z.next_eq hrt (fun h => hn (mem_union_left _ h)),mem_singleton] at he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  rw [he,← walk]
  rcases (Nat.succ_le_of_lt (mem_range.mp hd)).eq_or_lt with he | hlt
  · exact Or.inr (congrArg (Z.walk g) he)
  exact Or.inl (mem_image_of_mem _ (mem_range.mpr hlt))

lemma root_card :
    K.roots.card ≤ Z.points.card + Z.forks.card + K.extra.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut
