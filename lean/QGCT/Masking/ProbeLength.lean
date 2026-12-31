module

public import QGCT.Masking.ProbeBounded
public import QGCT.Masking.PositionCount

/-!
# Sharp tradeoff with total list length at every order

Repetitions count against the same position budget. No upper bound on
the order is required. The necessary criteria already apply to the
distinct positions and the sufficient construction loses only a
constant factor in length.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics

namespace Positions

variable {a h t : ℕ → ℕ}

theorem Required.cap_le (hr : Required a h) : ∀ᶠ n in atTop, h n ≤ n := by
  obtain ⟨d,hd⟩ := hr.1.resolves
  filter_upwards [hd] with n hn
  by_contra! he
  have := hn.pos
  simp [Nat.sub_eq_zero_of_le he.le] at this

theorem Required.add_two (hr : Required a h) : Required a (fun n => h n + 2) := by
  obtain ⟨hs,C,hC⟩ := hr
  refine ⟨?_,2*C+8,?_⟩
  · rw [scale_iff_bigO] at hs ⊢
    apply hs.trans
    apply IsBigO.of_bound 4
    apply Eventually.of_forall
    intro n
    simp only [Real.norm_natCast]
    have he : 2^(n-h n) ≤ 4*2^(n-(h n+2)) := by
      rw [show (4:ℕ) = 2^2 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast he
  filter_upwards [hC,eventually_ge_atTop 1] with n hn h1
  have hh : 0 < (a n+n)*digits n := Nat.mul_pos (by omega) (digits_pos _)
  have he : (h n+2)^2 ≤ 2*h n^2+8 := by
    zify
    nlinarith [sq_nonneg ((h n:ℤ)-2)]
  nlinarith only [he,hn,hh]

namespace Scalar

theorem sharp_selection (hr : Required a h) (ht : Scale t) :
    ∃ P : Pools, ∃ Q : Menus, Counted a Q ∧ LengthCap h Q ∧ TensorReconstruction t P ∧
      ∀ n f g, Same (Q n) (t n) f g ↔ Measured (P n) (t n) f g := by
  obtain ⟨P,hw,hp⟩ := hr.add_two.tensor ht
  obtain ⟨Q,hq,hl,he⟩ := bounded_select hw t
  refine ⟨P,Q,hq,?_,hp,he⟩
  filter_upwards [hl,hr.add_two.cap_le] with n hn hh
  intro q hq'
  apply (hn q hq').trans
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,show 2+(n-(h n+2))=n-h n by omega]

theorem length_reconstruction_iff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ LengthCap h Q ∧ Reconstruction t Q) ↔ Required a h ∧ Scale t := by
  constructor
  · rintro ⟨Q,ha,hc,hr⟩
    exact necessary ha hc.capped (Or.inl hr.size)
  rintro ⟨hr,ht⟩
  obtain ⟨P,Q,hq,hl,⟨B,hB,hp⟩,he⟩ := sharp_selection hr ht
  refine ⟨Q,hq,hl,B,hB,?_⟩
  filter_upwards [hp] with n hn
  exact fun f g hm => hn f g ((he n f g).mp hm)

theorem length_preservation_iff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ LengthCap h Q ∧ (PreservesSize t Q ∨ PreservesPrice t Q)) ↔
      Required a h ∧ Scale t := by
  constructor
  · rintro ⟨Q,ha,hc,hs⟩
    exact necessary ha hc.capped hs
  intro hh
  obtain ⟨Q,ha,hc,hr⟩ := (length_reconstruction_iff _ _ _).mpr hh
  exact ⟨Q,ha,hc,Or.inl hr.size⟩

theorem length_tradeoff (a h t : ℕ → ℕ) :
    (∃ Q, Counted a Q ∧ LengthCap h Q ∧ PreservesSize t Q ∧ PreservesPrice t Q) ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) ∧
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => ((2^(n-h n) : ℕ):ℝ)) ∧
      ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * (Nat.log 2 n+1) := by
  rw [← scale_iff_bigO,← scale_iff_bigO]
  change _ ↔ Scale t ∧ Required a h
  constructor
  · rintro ⟨Q,ha,hc,hs,_⟩
    exact (necessary ha hc.capped (Or.inl hs)).symm
  intro hh
  obtain ⟨Q,ha,hc,hr⟩ := (length_reconstruction_iff _ _ _).mpr hh.symm
  exact ⟨Q,ha,hc,hr.size,hr.price⟩

end Scalar
end Positions

end QGCT.Masking
