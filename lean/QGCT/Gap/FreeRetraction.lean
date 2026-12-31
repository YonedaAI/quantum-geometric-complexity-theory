module

public import QGCT.Gap.FreeSubstitution

/-!
# Mutual monotone self-dual substitutions

Both directions of substitution preserve the exact batch curve
and the full spectrum of integer prices. This is a finer invariant
than the maximum height of a descending chain.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

structure CubeMap (n m : ℕ) where
  map : BitString m → BitString n
  mono : Monotone map
  dual : ∀ x, map (mirror x) = mirror (map x)

namespace CubeMap

variable {n m k b : ℕ}

theorem free (u : CubeMap n m) : FreeSubstitution 2 u.map :=
  FreeSubstitution.two u.mono u.dual

def comp (u : CubeMap n m) (v : CubeMap m k) : CubeMap n k where
  map := u.map ∘ v.map
  mono := u.mono.comp v.mono
  dual x := by simp only [Function.comp_apply,v.dual,u.dual]

theorem decreases (u : CubeMap n m) (f : BooleanFunction n) :
    decrease (panel {f ∘ u.map}) ≤ decrease (panel {f}) :=
  FourCube.relabel_le _ _ _ u.mono (fun _ _ _ h => h)

theorem selfdual (u : CubeMap n m) {f : BooleanFunction n} (hf : SelfDual f) :
    SelfDual (f ∘ u.map) := by
  intro x
  simp only [Function.comp_apply,u.dual]
  exact hf _

end CubeMap

structure Mutual {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) where
  left : CubeMap n m
  right : CubeMap m n
  first : f ∘ left.map = g
  second : g ∘ right.map = f

namespace Mutual

variable {n m k b : ℕ} {f : BooleanFunction n} {g : BooleanFunction m} {h : BooleanFunction k}

def trans (u : Mutual f g) (v : Mutual g h) : Mutual f h where
  left := u.left.comp v.left
  right := v.right.comp u.right
  first := by change (f ∘ u.left.map) ∘ v.left.map = _; rw [u.first,v.first]
  second := by change (h ∘ v.right.map) ∘ u.right.map = _; rw [v.second,u.second]

def symm (u : Mutual f g) : Mutual g f :=
  ⟨u.right,u.left,u.second,u.first⟩

variable (u : Mutual f g)
include u

theorem selfdual (hf : SelfDual f) : SelfDual g :=
  u.first ▸ u.left.selfdual hf

theorem height : decrease (panel {g}) = decrease (panel {f}) := by
  have h₁ := u.left.decreases f
  have h₂ := u.right.decreases g
  rw [u.first] at h₁
  rw [u.second] at h₂
  exact le_antisymm h₁ h₂

theorem batch (N : ℕ) : invariantCost 2 {g} N = invariantCost 2 {f} N := by
  have h₁ := u.left.free.single f N
  have h₂ := u.right.free.single g N
  rw [u.first] at h₁
  rw [u.second] at h₂
  exact le_antisymm h₁ h₂

theorem ordinary : profileCost 2 {g} = profileCost 2 {f} := by
  rw [← invariant_one,← invariant_one,u.batch]

theorem rate : invariantRate 2 {g} = invariantRate 2 {f} := by
  simp only [invariantRate,profileRate,Nat.cast_one,div_one,Batch.rate]
  apply iInf_congr
  intro N
  change (invariantCost 2 {g} (N+1) : ℝ) / _ = (invariantCost 2 {f} (N+1) : ℝ) / _
  rw [u.batch]

theorem prices {p : SubmodPrice m b} (hp : ProfileInvariant 2 p.value) :
    ∃ q : SubmodPrice n b, ProfileInvariant 2 q.value ∧ q.value {f} = p.value {g} := by
  simpa only [u.first] using u.left.free.spectrum hp f

theorem budgets (b : ℕ) :
    (∃ p : SubmodPrice m b, AttainsProfile 2 {g} p) ↔
    (∃ p : SubmodPrice n b, AttainsProfile 2 {f} p) := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨q,hq,hv⟩ := u.prices hp
    exact ⟨q,hq,by rw [hv,he,u.rate]⟩
  rintro ⟨p,hp,he⟩
  obtain ⟨q,hq,hv⟩ := u.symm.prices hp
  exact ⟨q,hq,by rw [hv,he,u.rate]⟩

end Mutual

end QGCT.Gap.Slices
