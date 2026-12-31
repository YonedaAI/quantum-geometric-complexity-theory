module

public import QGCT.Masking.QuerySignalTolerance

/-!
# Affine leaves and direct sums of Boolean inputs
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

open Noise (oneBit)

theorem affine_part (hf : Low 2 f) :
    LinearPhase (fun x => f x ^^ f (origin n)) := by
  intro x y
  obtain ⟨b,hb,_⟩ := Noise.affine_failure hf x
  have hh : f x = (f (origin n) ^^ b) := by
    simpa [shift_comm x (origin n)] using hb (origin n)
  dsimp only
  rw [hb y,hh]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ c) =
    (((c ^^ b) ^^ c) ^^ (a ^^ c)) by decide) _ _ _

section
variable [NeZero n]

def shear (f : BooleanFunction n) (v x : BitString n) : BitString n :=
  fun i => x i ^^ ((f x ^^ x 0) && v i)

theorem pivot (hf : LinearPhase f) (hp : ∃ x, f x = true) :
    ∃ v, f v = true ∧ v 0 = true := by
  by_cases he : f (oneBit 0) = true
  · exact ⟨oneBit 0,he,by simp [oneBit]⟩
  obtain ⟨x,hx⟩ := hp
  cases hu : x 0 with
  | true => exact ⟨x,hx,hu⟩
  | false =>
    refine ⟨shift x (oneBit 0),?_,by simp [shift,oneBit,hu]⟩
    rw [hf,hx]
    simp [he]

theorem shear_linear (hf : LinearPhase f) (v x y : BitString n) :
    shear f v (shift x y) = shift (shear f v x) (shear f v y) := by
  funext i
  simp only [shear,hf x y,shift]
  exact (show ∀ a b c d e f g : Bool,
    ((a ^^ b) ^^ (((c ^^ d) ^^ (e ^^ f)) && g)) =
    ((a ^^ ((d ^^ e) && g)) ^^ (b ^^ ((c ^^ f) && g))) by decide) _ _ _ _ _ _ _

theorem shear_twice (hf : LinearPhase f) {v : BitString n} (hv : f v = true)
    (h₀ : v 0 = true) (x : BitString n) : shear f v (shear f v x) = x := by
  cases hh : (f x ^^ x 0) with
  | false =>
    have he : shear f v x = x := by funext i; simp [shear,hh]
    rw [he,he]
  | true =>
    have he : shear f v x = shift v x := by funext i; simp [shear,shift,hh]
    rw [he]
    have hw : (f (shift v x) ^^ shift v x 0) = true := by
      rw [hf,hv,shift,h₀]
      exact (show ∀ a b : Bool, (a ^^ b) = true → ((true ^^ a) ^^ (b ^^ true)) = true
        by decide) _ _ hh
    funext i
    rw [shear,hw]
    simp [shift]

theorem shear_head (f : BooleanFunction n) {v : BitString n} (h₀ : v 0 = true)
    (x : BitString n) : shear f v x 0 = f x := by
  simp [shear,h₀,Bool.xor_left_comm]

theorem linear_chart (hf : LinearPhase f) (hm : 0<m) (hn : m≤n) :
    ∃ P : Chart n m, P.Fixed f := by
  obtain ⟨P,hP⟩ := leading_fixed hm hn
  by_cases hp : ∃ x, f x = true
  · obtain ⟨v,hv,h₀⟩ := pivot hf hp
    let L := shear f v
    refine ⟨⟨P.drop ∘ L,L ∘ P.lift,?_,?_,?_⟩,?_⟩
    · intro x y; simp only [Function.comp_apply,L,shear_linear hf,P.down]
    · intro x y; simp only [Function.comp_apply,L,shear_linear hf,P.up]
    · intro x; simp only [Function.comp_apply,L,shear_twice hf hv h₀,P.section_id]
    intro x y he
    rw [← shear_head f h₀ x,← shear_head f h₀ y]
    exact hP _ _ he
  push Not at hp
  exact ⟨P,fun x y _ => by simp [hp]⟩
end

theorem affine_chart (hf : Low 2 f) (hm : 0<m) (hn : m≤n) :
    ∃ P : Chart n m, P.Fixed f := by
  let _ : NeZero n := ⟨(hm.trans_le hn).ne'⟩
  obtain ⟨P,hP⟩ := linear_chart (affine_part hf) hm hn
  refine ⟨P,fun x y he => ?_⟩
  have hh := hP x y he
  exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b by decide) _ _ _ hh

theorem low_tree (hf : Low (r+2) f) (hm : 0<m) (hn : m≤n) :
    Tree m r f := by
  induction r generalizing f with
  | zero => exact affine_chart hf hm hn
  | succ r ih => exact fun x _ => ih (hf x)

end Coherent.Quotients.Fusion

end QGCT.Masking
