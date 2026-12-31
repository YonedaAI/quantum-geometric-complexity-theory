module

public import QGCT.Langlands.ArithmeticActive

/-!
# Sections supported at one prescribed Frobenius transition
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField Finset

namespace QGCT.Langlands.Arithmetic


variable {G : Type*} [Group G] [Finite G] {D : Subgroup G} {F : G}

/-- Use successively the powers of a cyclic generator beginning at one
prescribed slot. Only the wrap-around transition can be nontrivial. -/
theorem cyclic_section (hF : ∀ x, x ∈ Subgroup.zpowers F) (base : G ⧸ D) :
    ∃ s : CosetSection D, ∀ i, i ≠ base → s.transition F i = 1 := by
  classical
  let g := (CosetSection.chosen D).rep
  have hg (i : G ⧸ D) : (g i : G ⧸ D) = i := (CosetSection.chosen D).projects i
  have ho (i : G ⧸ D) : ∃ n : ℕ, F^n • base = i := by
    obtain ⟨n,_,hn⟩ := mem_image.mp
      (mem_zpowers_iff_mem_range_orderOf.mp (hF (g i * (g base)⁻¹)))
    refine ⟨n,?_⟩
    calc
      F^n • base = F^n • (g base : G ⧸ D) := by rw [hg]
      _ = ((F^n * g base : G) : G ⧸ D) := rfl
      _ = i := by rw [hn,inv_mul_cancel_right,hg]
  let d (i : G ⧸ D) := Nat.find (ho i)
  have hd (i) : F^(d i) • base = i := Nat.find_spec (ho i)
  have hm (i) (n : ℕ) (h : F^n • base = i) : d i ≤ n := Nat.find_min' (ho i) h
  let s : CosetSection D := {
    rep := fun i => F^(d i) * g base
    projects := fun i => by
      change F^(d i) • (g base : G ⧸ D) = i
      rw [hg,hd] }
  refine ⟨s,fun i hi => ?_⟩
  have h₁ : d i ≤ d (F⁻¹ • i) + 1 := by
    apply hm
    rw [pow_succ',mul_smul,hd,smul_inv_smul]
  have hp : d i ≠ 0 := by
    intro hz
    have ha := hd i
    rw [hz,pow_zero,one_smul] at ha
    exact hi ha.symm
  have h₂ : d (F⁻¹ • i) ≤ d i - 1 := by
    apply hm
    apply MulAction.injective F
    dsimp only
    rw [← mul_smul,← pow_succ',Nat.sub_add_cancel (by omega),hd,smul_inv_smul]
  have he : F * s.rep (F⁻¹ • i) = s.rep i := by
    change F * (F^d (F⁻¹ • i) * g base) = F^d i * g base
    rw [← mul_assoc,← pow_succ',show d (F⁻¹ • i) + 1 = d i by omega]
  apply Subtype.ext
  rw [CosetSection.transition_val,he,inv_mul_cancel]
  rfl

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

theorem single_section (i : Q) :
    ∃ s : CosetSection H,
      (univ.filter fun q : Q => active h (s.transition (frob k p m) q)) = {i} := by
  obtain ⟨s,hs⟩ := cyclic_section (frob_generates k p m) i
  let S := univ.filter fun q : Q => active h (s.transition (frob k p m) q)
  have hh (q : Q) (hq : q∈S) : q=i := by
    by_contra hn
    have ht := (mem_filter.mp hq).2
    rw [hs q hn] at ht
    norm_num [active] at ht
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #S from (activeWeight_odd h s).pos)
  refine ⟨s,Subset.antisymm (fun q hq => mem_singleton.mpr (hh q hq)) ?_⟩
  rw [← hh j hj]
  exact singleton_subset_iff.mpr hj

theorem exists_unitWeight : ∃ s : CosetSection H, activeWeight h s = 1 := by
  obtain ⟨s,hs⟩ := single_section h (QuotientGroup.mk 1)
  exact ⟨s,by rw [activeWeight,hs,card_singleton]⟩

end QGCT.Langlands.Arithmetic
