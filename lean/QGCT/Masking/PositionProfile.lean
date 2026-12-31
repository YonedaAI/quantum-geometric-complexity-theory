module

public import QGCT.Masking.PositionMatch
public import QGCT.GeometricComplexity.JointMoments
public import QGCT.Masking.OddCounting

/-!
# Joint position profiles and a linear truncation

The profile of a pool is its multiset of rows under all translations.
Equality of profiles requires no involution. Positive joint counts on
subsets of at most n+1 positions determine the same data.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.GeometricComplexity

namespace Positions

variable {n k : ℕ} {f g : BooleanFunction n} {D : Pool n} {F G : Family n}

def sample (D : Pool n) (f : BooleanFunction n) (a : BitString n) (x : D) : Bool :=
  f (shift a x)

def Profile (D : Pool n) (f g : BooleanFunction n) : Prop :=
  ∃ e : Equiv.Perm (BitString n), ∀ a, sample D f a = sample D g (e a)

def Profiles (F : Family n) (f g : BooleanFunction n) : Prop :=
  ∀ D ∈ F, Profile D f g

theorem Profiles.mono (h : Profiles F f g) (hs : G ⊆ F) : Profiles G f g :=
  fun D hd => h D (hs hd)

theorem Matches.profiles (h : Matches F f g) : Profiles F f g := by
  intro D hd
  obtain ⟨e,_,he⟩ := h D hd
  exact ⟨e,fun a => funext fun x => he a _ x.property⟩

theorem profile_iff (D : Pool n) (f g : BooleanFunction n) :
    Profile D f g ↔ ∀ S : Finset D, S.card ≤ n+1 →
      jointCount (sample D f) univ S = jointCount (sample D g) univ S := by
  constructor
  · rintro ⟨e,he⟩ S _
    exact jointCount_eq_of_equiv _ _ e he S
  intro h
  apply exists_equiv_of_jointCount_eq _ _ (n+1) _ h
  simp [BitString]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem Profile.realized (h : Profile D f g) :
    ∃ b : BitString n, ∀ x ∈ D, f x = g (shift b x) := by
  obtain ⟨e,he⟩ := h
  refine ⟨e (fun _ => false),fun x hx => ?_⟩
  have hh := congrFun (he (fun _ => false)) ⟨x,hx⟩
  have h0 : shift (fun _ => false) x = x := by funext; simp [shift]
  simpa only [sample,h0] using hh

theorem Profile.moment_eq (h : Profile D f g)
    (xs : Fin k → BitString n) (hx : ∀ i, xs i ∈ D) :
    moment f xs = moment g xs := by
  obtain ⟨e,he⟩ := h
  exact Fintype.sum_equiv e _ _ fun a =>
    prod_congr rfl fun i _ => congrArg sign (congrFun (he a) ⟨xs i,hx i⟩)

end Positions

end QGCT.Masking
