module

public import QGCT.Masking.TripleSupport

/-!
# Punctured binary planes and the translation orbits of triples

Every orbit of three accepted points gives one punctured plane, and
every punctured plane is realized. Two nonzero distinct vectors on
such a plane determine the plane.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Triples

variable {n : ℕ} {f g : BooleanFunction n} {a b c : BitString n}
    {S T : Finset (BitString n)}

def plane (a b : BitString n) : Finset (BitString n) := {a,b,shift a b}

def IsPlane (S : Finset (BitString n)) : Prop :=
  ∃ a b, a ≠ origin n ∧ b ≠ origin n ∧ a ≠ b ∧ S = plane a b

@[simp] theorem mem_plane (a b c : BitString n) :
    c ∈ plane a b ↔ c = a ∨ c = b ∨ c = shift a b := by
  simp [plane]

theorem plane_valid (ha : a ≠ origin n) (hb : b ≠ origin n) (hab : a ≠ b) :
    IsPlane (plane a b) := ⟨a,b,ha,hb,hab,rfl⟩

theorem IsPlane.nonzero (h : IsPlane S) (ha : a ∈ S) : a ≠ origin n := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  rcases (mem_plane _ _ _).mp ha with rfl|rfl|rfl
  · exact hx
  · exact hy
  exact mt (shift_eq_origin _ _).mp hxy

theorem IsPlane.card (h : IsPlane S) : S.card = 3 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  exact card_eq_three.mpr
    ⟨x,y,shift x y,hxy,(shift_ne_left _ hy).symm,(shift_ne_right _ hx).symm,rfl⟩

theorem IsPlane.at_point (h : IsPlane S) (ha : a ∈ S) :
    ∃ x y, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ x ≠ a ∧ y ≠ a ∧ shift x y = a ∧ S = insert a {x,y} := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  have hu := shift_ne_left x hy
  have hv := shift_ne_right y hx
  rcases (mem_plane _ _ _).mp ha with h|h|h <;> subst a
  · exact ⟨y,shift x y,hv.symm,by simp,by simp,hxy.symm,hu,shift_twice_middle _ _,rfl⟩
  · exact ⟨x,shift x y,hu.symm,by simp,by simp,hxy,hv,shift_twice _ _,
      by ext; simp [or_left_comm]⟩
  exact ⟨x,y,hxy,by simp,by simp,hu.symm,hv.symm,rfl,
    by ext; simp [or_left_comm,or_comm]⟩

theorem IsPlane.span (h : IsPlane S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S = plane a b := by
  obtain ⟨x,y,_,_,_,_,_,rfl,he⟩ := h.at_point ha
  rw [he,mem_insert,mem_insert,mem_singleton] at hb
  rcases hb with h|rfl|rfl
  · exact (hab h.symm).elim
  · rw [he,plane,shift_twice_right]
  rw [he,plane,shift_twice_outer]
  ext
  simp [or_comm]

theorem IsPlane.eq_of_two (h : IsPlane S) (h' : IsPlane T)
    (ha : a ∈ S) (ha' : a ∈ T) (hb : b ∈ S) (hb' : b ∈ T) (hab : a ≠ b) : S = T :=
  (h.span ha hb hab).trans (h'.span ha' hb' hab).symm

theorem differences_plane (hf : Phase.count f = 3) : IsPlane (differences f) := by
  obtain ⟨x,y,z,hx,hy,hz,ha⟩ := card_eq_three.mp hf
  refine ⟨shift x y,shift x z,mt (shift_eq_origin _ _).mp hx,
    mt (shift_eq_origin _ _).mp hy,(Rigidity.translate x).injective.ne hz,?_⟩
  rw [differences_three hx hy hz ha,plane,shift_cancel]

theorem IsPlane.realized (h : IsPlane S) :
    ∃ f : BooleanFunction n, Phase.count f = 3 ∧ differences f = S := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  let f : BooleanFunction n := fun x => decide (x ∈ ({origin n,a,b} : Finset _))
  have hf : Quantum.accepting f = {origin n,a,b} := by
    ext x
    simp [f,Quantum.accepting]
  exact ⟨f,card_eq_three.mpr ⟨_,_,_,ha.symm,hb.symm,hab,hf⟩,
    by rw [differences_three ha.symm hb.symm hab hf,shift_origin,shift_origin,plane]⟩

theorem two_queries (hf : Phase.count f = 3) :
    ∃ a b : BitString n, a ≠ origin n ∧ b ≠ origin n ∧ a ≠ b ∧
      ∀ g : BooleanFunction n, Phase.count g = 3 →
        (IsTranslate f g ↔ pairMeasurement f a < pairMeasurement g a + 8 ∧
          pairMeasurement f b < pairMeasurement g b + 8) := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := differences_plane hf
  refine ⟨a,b,ha,hb,hab,?_⟩
  intro g hg
  rw [translation_iff hf hg,pair_three hf ha,pair_three hf hb,pair_three hg ha,pair_three hg hb]
  have h₁ : a ∈ differences f := by simp [he]
  have h₂ : b ∈ differences f := by simp [he]
  rw [ite_eq_left h₁,ite_eq_left h₂]
  constructor
  · intro h
    rw [← h,ite_eq_left h₁,ite_eq_left h₂]
    constructor <;> linarith
  rintro ⟨h₃,h₄⟩
  have h₅ : a ∈ differences g := by
    by_contra hn
    rw [ite_eq_right hn] at h₃
    linarith
  have h₆ : b ∈ differences g := by
    by_contra hn
    rw [ite_eq_right hn] at h₄
    linarith
  exact he.trans ((differences_plane hg).span h₅ h₆ hab).symm

end Triples

end QGCT.Masking
