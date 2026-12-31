module

public import QGCT.GeometricComplexity.Compression

/-!
# The first possible degree of an orbit separator

A monomial of degree at most r involves at most r entries. Restrict
to just those coordinates. Every resulting matrix factors through
an r-dimensional bond. If an equation vanishes on an orbit of rank r,
the restricted equation is therefore zero over the infinite field ℂ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix MvPolynomial Finset

namespace QGCT.GeometricComplexity.Orbit

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {p : Equation I}

theorem Vanishes.restrict (h : Vanishes p A) (S : Finset (I × I)) (hs : S.card ≤ A.rank) :
    killCompl (Subtype.val_injective (p := (· ∈ S))) p = 0 := by
  classical
  apply MvPolynomial.funext
  intro x
  let L : Matrix I S ℂ := Matrix.of fun i u => if u.val.1 = i then x u else 0
  let R : Matrix S I ℂ := Matrix.of fun u j => if u.val.2 = j then 1 else 0
  let f : S → I × I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have he : (aeval (R := ℂ) x).comp (killCompl hf) = aeval (fun u : I × I => (L*R) u.1 u.2) := by
    apply MvPolynomial.algHom_ext
    intro ij
    rw [AlgHom.comp_apply,killCompl,aeval_X,aeval_X,Matrix.mul_apply]
    split
    next hij =>
      obtain ⟨t,rfl⟩ := hij
      rw [Equiv.ofInjective_symm_apply,aeval_X,sum_eq_single_of_mem t (mem_univ _)]
      · simp [L,R,f]
      intro u _ hu
      by_cases hx : u.val.1 = t.val.1
      · have hy : u.val.2 ≠ t.val.2 := fun h' => hu (Subtype.ext (Prod.ext hx h'))
        simp [R,f,hy]
      simp [L,f,hx]
    next hij =>
      rw [map_zero]
      symm
      apply sum_eq_zero
      intro u _
      by_cases hx : u.val.1 = ij.1
      · have hy : u.val.2 ≠ ij.2 := fun h' => hij ⟨u,Prod.ext hx h'⟩
        simp [R,hy]
      simp [L,hx]
  rw [map_zero, ← aeval_eq_eval]
  change ((aeval (R := ℂ) x).comp (killCompl hf)) p = 0
  rw [he, aeval_eq_eval]
  exact h.product (by rwa [Fintype.card_coe]) L R

theorem Vanishes.degree (h : Vanishes p A) (hp : p ≠ 0) : A.rank < p.totalDegree := by
  classical
  by_contra! hd
  apply hp
  apply MvPolynomial.ext
  intro m
  change p.coeff m = 0
  by_contra hn
  have hm := (le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hd
  have hc : m.support.card ≤ A.rank := by
    apply le_trans _ hm
    have he : m.support.card = ∑ _ ∈ m.support, (1:ℕ) := by simp
    rw [he]
    exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  let f : m.support → I × I := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hs : ↑m.support ⊆ Set.range f := fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have ht := coeff_killCompl hf (p := p) (s := m.comapDomain f hf.injOn)
  rw [m.mapDomain_comapDomain f hf hs, h.restrict m.support hc] at ht
  exact hn ht.symm

variable {W : Type*} [Fintype W] [DecidableEq W]

def Separates (S : Set (Matrix I I ℂ)) (B : Matrix I I ℂ) (p : Equation I) : Prop :=
  (∀ A ∈ S, Vanishes p A) ∧ atMatrix B p ≠ 0

/-- The smallest degree equals one plus the greatest comparison rank.
A principal minor attains it. -/
theorem least_degree {S : Set (Matrix (Option W) (Option W) ℂ)}
    {A' : Matrix (Option W) (Option W) ℂ} (u : W → Bool) (ha : A' ∈ S) (hm : ∀ B ∈ S, B.rank ≤ A'.rank)
    (hh : Phase.pointed u ∉ hull S) :
    IsLeast {d | ∃ p, Separates S (Phase.pointed u) p ∧ p.totalDegree = d} (A'.rank + 1) := by
  have hl (p) (hp : Separates S (Phase.pointed u) p) : A'.rank < p.totalDegree :=
    (hp.1 A' ha).degree (fun he => hp.2 (by rw [he,map_zero]))
  constructor
  · obtain ⟨i,hi⟩ := pointed_minor u (show A'.rank + 1 ≤ _ from
      (pointed_outside S u).mp hh A' ha)
    have hp : Separates S (Phase.pointed u) (minor i i) :=
      ⟨fun B hb => minor_vanishes _ _ (Nat.lt_succ_of_le (hm B hb)), by rw [hi]; exact one_ne_zero⟩
    exact ⟨_,hp,le_antisymm (minor_degree i i) (hl _ hp)⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hl _ hp

end QGCT.GeometricComplexity.Orbit
