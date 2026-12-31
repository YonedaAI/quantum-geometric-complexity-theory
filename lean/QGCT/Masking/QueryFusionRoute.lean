module

public import QGCT.Masking.QueryFusionJoint

/-!
# Lifting parity lists through quotient maps and coordinate differences

Every finite measurement in the compressed frame argument is a
quadratic expression in queried parities. Pulling back such an
expression keeps the support size unchanged.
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

open Sparsify (ListFrame)
open Cycles (row)
open Fingerprint (character)
open Noise (diff)
open QGCT.Langlands.Arithmetic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type} [Fintype I] {s t q l : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def Route (t k : ℕ) (φ : BooleanFunction n → BooleanFunction m) :=
  ∀ S : Finset (BitString m), #S ≤ k → ∃ T : Finset (BitString n), #T ≤ t ∧
    ∀ f, character f T = character (φ f) S

theorem project_route (P : Chart n m) (k : ℕ) :
    Route k k (fun f => f ∘ P.lift) := by
  intro S hS
  refine ⟨S.image P.lift,card_image_le.trans hS,fun f => ?_⟩
  have hi : Function.Injective P.lift := Function.LeftInverse.injective P.section_id
  rw [character,QGCT.Langlands.Arithmetic.walsh,prod_image hi.injOn]
  rfl

theorem difference_route (x : BitString n) (hk : 2*k ≤ t) :
    Route t k (fun f => diff f x) := by
  intro S hS
  let T := S.image (shift x)
  have ht : #T ≤ k := card_image_le.trans hS
  let u : masks n k := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hS⟩⟩
  let v : masks n k := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ht⟩⟩
  refine ⟨(Witness.mismatch u v).val,(Witness.mismatch u v).property.trans hk,fun f => ?_⟩
  rw [← Witness.multiply f u v]
  have hi : Function.Injective (shift x) := (Rigidity.translate x).injective
  simp only [character,QGCT.Langlands.Arithmetic.walsh,u,v,T,prod_image hi.injOn,
    diff,Noise.combine,translates,phaseSign_xor,prod_mul_distrib]

theorem Route.frame {φ : BooleanFunction n → BooleanFunction m} (h : Route t k φ)
    (D : ListFrame m k I H) :
    ∃ E : ListFrame n t I H, ∀ f, E.value f = D.value (φ f) := by
  choose T hT ht using fun i => h _ (D.length i)
  refine ⟨⟨T,hT,D.p,D.unit,D.x,D.frame⟩,fun f => ?_⟩
  simp only [ListFrame.value,ListFrame.entry,ht]

theorem row_difference (f : BooleanFunction n) (x : BitString n) (a : Fin c → BitString n) :
    row (diff f x) c a = diff (row f c a) x := by
  induction c with
  | zero => funext; simp [row,diff,Noise.combine,translates]
  | succ c ih => rw [row,row,Noise.diff_combine,Noise.diff_translate,ih]

theorem row_project (P : Chart n m) (f : BooleanFunction m) (a : Fin c → BitString n) :
    row (f ∘ P.drop) c a ∘ P.lift = row f c (P.drop ∘ a) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    funext y
    have hh := congrFun (ih (fun i => a i.succ)) y
    simp only [row,Noise.combine,translates,Function.comp_apply,P.down,P.section_id]
    exact congrArg (_ ^^ ·) hh

end Coherent.Quotients.Fusion

end QGCT.Masking
