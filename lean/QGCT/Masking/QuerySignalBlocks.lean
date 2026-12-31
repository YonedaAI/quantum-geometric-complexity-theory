module

public import QGCT.Masking.QuerySignalGaugeLaw

/-!
# Disjoint controls with bounded derivative support
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

theorem coordinate_chart {S : Finset (Fin n)} (hs : #S ≤ m) (hm : m ≤ n)
    (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) :
    ∃ P : Chart n m, P.Fixed f := by
  obtain ⟨T,hT,hc⟩ := exists_superset_card_eq hs (by simpa using hm)
  let e : T ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using hc)
  let P : Chart n m := {
    drop x i := x (e.symm i)
    lift x j := if h : j ∈ T then x (e ⟨j,h⟩) else false
    down _ _ := rfl
    up x y := by funext i;by_cases h : i ∈ T <;> simp [shift,h]
    section_id x := by funext i;simp
  }
  refine ⟨P,fun x y he => hf x y fun i hi => ?_⟩
  simpa [P] using congrFun he (e ⟨i,hT hi⟩)

def LocalDerivative (m : ℕ) (f : BooleanFunction n) :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), #S ≤ m ∧
    ∀ x y : BitString n, (∀ j ∈ S, x j = y j) → diff f (oneBit i) x = diff f (oneBit i) y

theorem local_short (hn : n ≤ m) (f : BooleanFunction n) : LocalDerivative m f := by
  intro i
  refine ⟨univ,by simpa using hn,fun x y he => ?_⟩
  rw [show x=y from funext fun j => he j (mem_univ _)]

theorem LocalDerivative.tree (h : LocalDerivative m f) (hm : m ≤ n) : Tree m 1 f := by
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · obtain ⟨P⟩ := chart_of_le hm
    exact ⟨P,fun x y _ => by simp [diff,combine,translates,shift_origin]⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨S,hs,he⟩ := h i
  exact coordinate_chart hs hm he

theorem split_diff (f : BooleanFunction n) (g : BooleanFunction p) (a : BitString (n+p)) :
    diff (split_xor f g) a = split_xor (diff f (front n p a)) (diff g (back n p a)) := by
  funext x
  simp only [diff,combine,translates,split_xor]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
    ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem zero_diff (f : BooleanFunction n) (x : BitString n) : diff f (origin n) x = false := by
  simp [diff,combine,translates,shift_origin]

theorem LocalDerivative.split {u : BooleanFunction p} (hf : LocalDerivative m f)
    (hu : LocalDerivative m u) : LocalDerivative m (split_xor f u) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨S,hS,he⟩ := hf i
    have ha : front n p (oneBit (Fin.castAdd p i)) = oneBit i := by
      funext j
      simp [front,oneBit]
    have hb : back n p (oneBit (Fin.castAdd p i)) = origin p := by
      funext j
      simp [back,oneBit,origin,(Fin.castAdd_ne_natAdd i j).symm]
    refine ⟨S.image (Fin.castAdd p),card_image_le.trans hS,fun x y hx => ?_⟩
    rw [split_diff,ha,hb,split_xor,split_xor,zero_diff,zero_diff]
    rw [he (front n p x) (front n p y) (fun j hj => hx _ (mem_image_of_mem _ hj))]
  | right i =>
    obtain ⟨S,hS,he⟩ := hu i
    have ha : front n p (oneBit (Fin.natAdd n i)) = origin n := by
      funext j
      simp [front,oneBit,origin,Fin.castAdd_ne_natAdd]
    have hb : back n p (oneBit (Fin.natAdd n i)) = oneBit i := by
      funext j
      simp [back,oneBit]
    refine ⟨S.image (Fin.natAdd n),card_image_le.trans hS,fun x y hx => ?_⟩
    rw [split_diff,ha,hb,split_xor,split_xor,zero_diff,zero_diff]
    rw [he (back n p x) (back n p y) (fun j hj => hx _ (mem_image_of_mem _ hj))]

theorem balance_diff (a x : BitString (n+1)) :
    diff (balance f) a x = (a 0 ^^ diff f (rest a) (rest x)) := by
  simp only [diff,combine,balance,translates,Noise.rest_shift,show shift a x 0 = (x 0 ^^ a 0)
    from rfl]
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ ((a ^^ c) ^^ d)) =
    (c ^^ (b ^^ d)) by decide) _ _ _ _

theorem LocalDerivative.balance (hf : LocalDerivative m f) : LocalDerivative m (Noise.balance f) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    have hr : rest (oneBit (0 : Fin (n+1))) = origin n := by
      funext j
      simp [rest,oneBit,origin]
    refine ⟨∅,by simp,fun x y _ => ?_⟩
    rw [balance_diff,balance_diff,hr,zero_diff,zero_diff]
  | succ i =>
    obtain ⟨S,hS,he⟩ := hf i
    have hr : rest (oneBit i.succ) = oneBit i := by
      funext j
      simp [rest,oneBit]
    refine ⟨S.image Fin.succ,card_image_le.trans hS,fun x y hx => ?_⟩
    rw [balance_diff,balance_diff,hr,he (rest x) (rest y) (fun j hj => hx _ (mem_image_of_mem _ hj))]

end Coherent.Quotients.Fusion

end QGCT.Masking
