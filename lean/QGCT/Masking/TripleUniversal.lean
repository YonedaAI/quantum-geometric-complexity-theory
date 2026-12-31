module

public import QGCT.Masking.TripleQueries

/-!
# Which common query sets identify every triple?

Among omitted nonzero displacements, unordered pairs of distinct
elements must have distinct sums. In addition the omitted set may
contain at most one punctured plane. Together these conditions suffice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Triples

variable {n : ℕ} {Q B S T : Finset (BitString n)} {a b v : BitString n}

def omitted (Q : Finset (BitString n)) : Finset (BitString n) :=
  (univ.erase (origin n)) \ Q

@[simp] theorem mem_omitted : v ∈ omitted Q ↔ v ≠ origin n ∧ v ∉ Q := by
  simp [omitted]

def PairSumsInjective (B : Finset (BitString n)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ z ∈ B, ∀ w ∈ B, z ≠ w →
    shift x y = shift z w → ({x,y} : Finset _) = {z,w}

def AtMostOnePlane (B : Finset (BitString n)) : Prop :=
  ∀ S T, IsPlane S → IsPlane T → S ⊆ B → T ⊆ B → S = T

theorem erase_sum (ha : a ≠ origin n) (hb : b ≠ origin n) :
    (plane a b).erase (shift a b) = {a,b} := by
  ext x
  rw [mem_erase,mem_plane,mem_insert,mem_singleton]
  have h₁ := shift_ne_left a hb
  have h₂ := shift_ne_right b ha
  grind

theorem Universal.pairSums (hu : Universal Q) : PairSumsInjective (omitted Q) := by
  intro x hx y hy hxy z hz w hw hzw he
  rw [mem_omitted] at hx hy hz hw
  have hs := plane_valid hx.1 hy.1 hxy
  have ht := plane_valid hz.1 hw.1 hzw
  have hh : plane x y = plane z w := by
    apply universal_iff_planes.mp hu _ _ hs ht
    intro v hv
    rw [mem_plane,mem_plane,he]
    grind
  rw [← erase_sum hx.1 hy.1,← erase_sum hz.1 hw.1,hh,he]

theorem Universal.onePlane (hu : Universal Q) : AtMostOnePlane (omitted Q) := by
  intro S T hs ht hs' ht'
  apply universal_iff_planes.mp hu _ _ hs ht
  intro v hv
  exact iff_of_false (fun h => (mem_omitted.mp (hs' h)).2 hv)
    (fun h => (mem_omitted.mp (ht' h)).2 hv)

theorem universal_iff (Q : Finset (BitString n)) :
    Universal Q ↔ PairSumsInjective (omitted Q) ∧ AtMostOnePlane (omitted Q) := by
  refine ⟨fun h => ⟨h.pairSums,h.onePlane⟩,fun ⟨hp,hu⟩ => universal_iff_planes.mpr ?_⟩
  intro S T hs ht he
  by_cases h : ∃ v ∈ Q, v ∈ S
  · obtain ⟨v,hv,hvs⟩ := h
    have hvt := (he v hv).mp hvs
    by_contra hn
    have hs' {x : BitString n} (hx : x ∈ S) (hxv : x ≠ v) : x ∈ omitted Q :=
      mem_omitted.mpr ⟨hs.nonzero hx,fun hq =>
        hn (hs.eq_of_two ht hx ((he x hq).mp hx) hvs hvt hxv)⟩
    have ht' {x : BitString n} (hx : x ∈ T) (hxv : x ≠ v) : x ∈ omitted Q :=
      mem_omitted.mpr ⟨ht.nonzero hx,fun hq =>
        hn (hs.eq_of_two ht ((he x hq).mpr hx) hx hvs hvt hxv)⟩
    obtain ⟨x,y,hxy,hx,hy,hxv,hyv,h₁,hS⟩ := hs.at_point hvs
    obtain ⟨z,w,hzw,hz,hw,hzv,hwv,h₂,hT⟩ := ht.at_point hvt
    have hh := hp x (hs' hx hxv) y (hs' hy hyv) hxy z (ht' hz hzv) w (ht' hw hwv) hzw
      (h₁.trans h₂.symm)
    exact hn (by rw [hS,hT,hh])
  apply hu _ _ hs ht
  · exact fun v hv => mem_omitted.mpr ⟨hs.nonzero hv,fun hq => h ⟨v,hq,hv⟩⟩
  exact fun v hv => mem_omitted.mpr ⟨ht.nonzero hv,fun hq => h ⟨v,hq,(he v hq).mpr hv⟩⟩

end Triples

end QGCT.Masking
