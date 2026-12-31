module

public import QGCT.Masking.Centered

/-!
# The local decoding formula at weight three

The nonzero difference set is a punctured binary plane. Translating
by the XOR of the three points takes the support onto that very set,
so each output requires only the corresponding pair entry.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Triples

variable {n : ℕ} {f g : BooleanFunction n} {a b x y z : BitString n}

@[simp] theorem shift_right_origin (x : BitString n) : shift x (origin n) = x := by
  rw [shift_comm,shift_origin]

@[simp] theorem shift_eq_origin (x y : BitString n) : shift x y = origin n ↔ x = y := by
  rw [← shift_self x]
  exact ((translate x).injective.eq_iff (a := y) (b := x)).trans eq_comm

@[simp] theorem shift_twice_right (x y : BitString n) : shift (shift x y) x = y := by
  rw [shift_comm,shift_twice]

@[simp] theorem shift_twice_middle (x y : BitString n) : shift x (shift y x) = y := by
  rw [shift_comm y x,shift_twice]

@[simp] theorem shift_twice_outer (x y : BitString n) : shift (shift x y) y = x := by
  rw [shift_comm,shift_twice_middle]

@[simp] theorem shift_cancel (x y z : BitString n) :
    shift (shift x y) (shift x z) = shift y z := by
  funext i
  simp [shift,Bool.xor_comm,Bool.xor_left_comm]

@[simp] theorem shift_ne_left (x : BitString n) (h : y ≠ origin n) : shift x y ≠ x := by
  intro he
  apply h
  rw [← shift_twice x y,he,shift_self]

@[simp] theorem shift_ne_right (y : BitString n) (h : x ≠ origin n) : shift x y ≠ y := by
  rw [shift_comm]
  exact shift_ne_left _ h

theorem pairCount_pos (f : BooleanFunction n) (v : BitString n) :
    0 < pairCount f v ↔ ∃ x ∈ Quantum.accepting f, ∃ y ∈ Quantum.accepting f, v = shift x y := by
  rw [pairCount,card_pos]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,h₁⟩,shift v x,mem_filter.mpr ⟨mem_univ _,h₂⟩,
      (shift_twice_middle _ _).symm⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,by
    rw [shift_twice_right]; exact (mem_filter.mp hy).2⟩⟩

theorem differences_three (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (ha : Quantum.accepting f = {x,y,z}) :
    differences f = {shift x y,shift x z,shift y z} := by
  ext v
  rw [mem_differences,pairCount_pos,ha]
  simp only [mem_insert,mem_singleton]
  have h₁ : shift x y ≠ origin n := mt (shift_eq_origin _ _).mp hx
  have h₂ : shift x z ≠ origin n := mt (shift_eq_origin _ _).mp hy
  have h₃ : shift y z ≠ origin n := mt (shift_eq_origin _ _).mp hz
  constructor
  · rintro ⟨hn,u,hu,t,ht,rfl⟩
    rcases hu with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> grind [shift_self,shift_comm]
  rintro (rfl|rfl|rfl)
  · exact ⟨h₁,x,by simp,y,by simp,rfl⟩
  · exact ⟨h₂,x,by simp,z,by simp,rfl⟩
  exact ⟨h₃,y,by simp,z,by simp,rfl⟩

theorem center_three (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (ha : Quantum.accepting f = {x,y,z}) : center f = shift x (shift y z) := by
  funext i
  apply zs_injective
  rw [center_sign,ha,prod_insert (by simp [hx,hy]),prod_insert (by simp [hz]),prod_singleton]
  simp only [shift,zs_xor]
  ring

theorem centered_three (hf : Phase.count f = 3) :
    Quantum.accepting (centered f) = differences f := by
  obtain ⟨x,y,z,hx,hy,hz,ha⟩ := card_eq_three.mp hf
  rw [differences_three hx hy hz ha]
  ext v
  have he : v ∈ Quantum.accepting (centered f) ↔ shift (center f) v ∈ Quantum.accepting f := by
    rw [Quantum.accepting,Quantum.accepting,mem_filter,mem_filter]
    simp [centered]
  have hw (a : BitString n) : shift (center f) v = a ↔ v = shift (center f) a := by
    constructor <;> intro he
    · rw [← he,shift_twice]
    rw [he,shift_twice]
  rw [he,ha]
  have h₁ : shift (center f) x = shift y z := by rw [center_three hx hy hz ha,shift_twice_right]
  have h₂ : shift (center f) y = shift x z := by
    rw [center_three hx hy hz ha]
    funext i
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  have h₃ : shift (center f) z = shift x y := by
    rw [center_three hx hy hz ha]
    funext i
    simp [shift,Bool.xor_comm,Bool.xor_left_comm]
  simp only [mem_insert,mem_singleton,hw,h₁,h₂,h₃]
  tauto

theorem pairCount_three (hf : Phase.count f = 3) {v : BitString n} (hv : v ≠ origin n) :
    pairCount f v = if v ∈ differences f then 2 else 0 := by
  obtain ⟨k,hk⟩ := pairCount_even f hv
  have hl := pairCount_le f v
  by_cases hm : v ∈ differences f
  · rw [ite_eq_left hm]
    have hp := ((mem_differences f v).mp hm).2
    omega
  rw [ite_eq_right hm]
  exact Nat.eq_zero_of_not_pos fun hp => hm ((mem_differences f v).mpr ⟨hv,hp⟩)

theorem pair_three (hf : Phase.count f = 3) {v : BitString n} (hv : v ≠ origin n) :
    pairMeasurement f v = (2:ℝ)^n - 12 + if v ∈ differences f then 8 else 0 := by
  rw [pairMeasurement_eq,hf,pairCount_three hf hv]
  split <;> norm_num

theorem local_recovery (hf : Phase.count f = 3) (v : BitString n) :
    centered f v = true ↔ v ≠ origin n ∧ (2:ℝ)^n - 12 < pairMeasurement f v := by
  have he : centered f v = true ↔ v ∈ differences f := by
    rw [← centered_three hf]
    simp [Quantum.accepting]
  by_cases hv : v = origin n
  · rw [he]; simp [hv]
  rw [he,pair_three hf hv]
  split <;> simp_all

theorem pair_eq (hf : Phase.count f = 3) (hg : Phase.count g = 3) (v : BitString n) :
    pairMeasurement f v = pairMeasurement g v ↔ (v ∈ differences f ↔ v ∈ differences g) := by
  by_cases hv : v = origin n
  · simp [hv,pairMeasurement_eq,hf,hg]
  rw [pair_three hf hv,pair_three hg hv,add_right_inj]
  split_ifs <;> simp_all

theorem translation_iff (hf : Phase.count f = 3) (hg : Phase.count g = 3) :
    IsTranslate f g ↔ differences f = differences g := by
  rw [← pairCount_iff_translation (by rw [hf]; decide)]
  constructor
  · intro h
    ext v
    rw [mem_differences,mem_differences,h]
  intro h v
  by_cases hv : v = origin n
  · simp [hv,hf,hg]
  rw [pairCount_three hf hv,pairCount_three hg hv,h]

end Triples

end QGCT.Masking
