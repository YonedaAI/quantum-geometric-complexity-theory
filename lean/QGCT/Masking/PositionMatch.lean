module

public import QGCT.Masking.PositionAddress

/-!
# Matching the whole translated sample on each position pool

The argument and address offsets stay fixed. Interpolate on just the
visible arguments, and apply the resulting coefficient translation.
This involution matches every position in the pool at once, without
any limit on the number of positions or on the order of a statistic.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {n m k r : ℕ}

def MatchOn (f g : BooleanFunction n) (D : Pool n) : Prop :=
  ∃ e : Equiv.Perm (BitString n), Function.Involutive e ∧
    ∀ a x, x ∈ D → f (shift a x) = g (shift (e a) x)

def Matches (F : Family n) (f g : BooleanFunction n) : Prop := ∀ D ∈ F, MatchOn f g D

theorem Matches.refl (F : Family n) (f : BooleanFunction n) : Matches F f f :=
  fun _ _ => ⟨Equiv.refl _,fun _ => rfl,fun _ _ _ => rfl⟩

theorem MatchOn.sum_eq {f g : BooleanFunction n} {D : Pool n} (h : MatchOn f g D)
    {V : Type*} [AddCommMonoid V] (T : (D → Bool) → V) :
    ∑ a, T (fun x => f (shift a x)) = ∑ a, T (fun x => g (shift a x)) := by
  obtain ⟨e,_,he⟩ := h
  exact Fintype.sum_equiv e _ _ fun a => congrArg T (funext fun x => he a _ x.property)

theorem MatchOn.moment_eq {f g : BooleanFunction n} {D : Pool n} (h : MatchOn f g D)
    {ℓ : ℕ} (xs : Fin ℓ → BitString n) (hx : ∀ i, xs i ∈ D) :
    moment f xs = moment g xs := by
  obtain ⟨e,_,he⟩ := h
  exact Fintype.sum_equiv e _ _ fun a =>
    prod_congr rfl fun i _ => congrArg sign (he a _ (hx i))

variable [NeZero m] (A : BitString m → BitString r)

def onGraph (k : ℕ) (A : BitString m → BitString r) (h : BooleanFunction m) :
    BooleanFunction (Width k m r) := fun x =>
  decide (A (offset k m r x).1 = (offset k m r x).2) &&
    table m k h (front (k*m+m) r x)

theorem onGraph_injective (k : ℕ) : Function.Injective (onGraph k A) := by
  intro f g he
  apply table_injective k
  funext x
  have hh := congrFun he (Fin.append x (A (argumentWord k m x)))
  simpa only [onGraph,offset,front_append,back_append,decide_eq_true_eq,decide_true,
    Bool.true_and] using hh

def permute (δ : Offset m r → Fin k → WordField m) (a : BitString (Width k m r)) :
    BitString (Width k m r) :=
  Fin.append (adjust (wordBasis m) (fun y => δ (y,back (k*m+m) r a))
    (front (k*m+m) r a)) (back (k*m+m) r a)

theorem permute_involutive (δ : Offset m r → Fin k → WordField m) :
    Function.Involutive (permute δ) := by
  intro a
  simp only [permute,front_append,back_append]
  rw [adjust_involutive,append_front_back]

theorem offset_permute (δ : Offset m r → Fin k → WordField m) (a : BitString (Width k m r)) :
    offset k m r (permute δ a) = offset k m r a := by
  simp [offset,permute]

theorem permute_effect (δ : Offset m r → Fin k → WordField m)
    (a x : BitString (Width k m r)) :
    evaluationBit (wordBasis m) 0 k (front (k*m+m) r (shift (permute δ a) x)) =
      (evaluationBit (wordBasis m) 0 k (front (k*m+m) r (shift a x)) ^^
        coord (wordBasis m) 0 (evaluate (δ (offset k m r a))
          (encode (wordBasis m) (offset k m r (shift a x)).1))) := by
  change evaluationBit _ _ _ (shift (front _ _ (permute δ a)) (front _ _ x)) = _
  rw [permute,front_append,adjust_evaluation]
  rfl

theorem Sparse.matches {F : Family (Width k m r)} (hs : Sparse k A F)
    (f g : BooleanFunction m) : Matches F (onGraph k A f) (onGraph k A g) := by
  intro D hd
  let b := wordBasis m
  let target (y : WordField m) :=
    setCoord b 0 (f ((encode b).symm y) ^^ g ((encode b).symm y))
  have interp (u : Offset m r) : ∃ z : Fin k → WordField m, ∀ y ∈ visible (k := k) A D u,
      evaluate z (encode b y) = target (encode b y) := by
    let S := visible (k := k) A D u
    obtain ⟨z,hz⟩ := exists_evaluate_eq
      (fun i => encode b (S.equivFin.symm i).val) (hs D hd u) target
    refine ⟨z,fun y hy => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hz (S.equivFin ⟨y,hy⟩)
  choose δ hδ using interp
  refine ⟨(permute_involutive δ).toPerm _,permute_involutive δ,?_⟩
  intro a x hx
  change _ = onGraph k A g (shift (permute δ a) x)
  have hv : offset k m r (shift (permute δ a) x) = offset k m r (shift a x) := by
    rw [offset_shift,offset_permute,offset_shift]
  rw [onGraph,onGraph,hv]
  by_cases hh : A (offset k m r (shift a x)).1 = (offset k m r (shift a x)).2
  · have he := hδ _ _ (mem_visible hx hh)
    have hy := congrArg Prod.fst hv
    change argumentWord k m (front _ _ (shift (permute δ a) x)) =
      (offset k m r (shift a x)).1 at hy
    rw [table,table,masked,masked,permute_effect,hy,he]
    simp only [target,b,Equiv.symm_apply_apply,coord_setCoord,Bool.xor_assoc,Bool.xor_self,
      Bool.xor_false]
    rfl
  simp [hh]

end Positions

end QGCT.Masking
