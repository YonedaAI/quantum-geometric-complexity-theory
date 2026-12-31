module

public import QGCT.Masking.QueryFusionChannels

/-!
# Quotient criteria for arithmetic places and coherent experiments

Unrestricted measurements see every positive bounded power. For
support-limited measurements the converse uses the product of the
precision base and the square root of the support growth base.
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

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

theorem arithmetic {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (Y : ℕ → ℕ → Set (Place K))
    (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.high_capped (Mixed.cycles H Y) (adjust α b)) :
    Criterion α (Mixed.visible H Y (adjust α b)) (Mixed.places h s t Y b) := by
  rw [Mixed.places_eq h s t Y (by linarith : 0 < b),Mixed.visible_eq]
  exact entries ha hl hb hw

theorem unrestricted (α : ℝ) (hb : 2 ≤ b) (hw : ∀ n t, ∀ c ∈ W n t, c ≤ j) :
    Criterion α (Joint.active W) (Joint.full W b) := by
  constructor
  · intro r K hK f g hh
    exact (Joint.unrestricted hb hw).upper K hK f g
      (hh.mono fun _ hn => hn.imp_right And.right)
  refine ⟨2,by norm_num,fun _ => 0,by fun_prop,Eventually.of_forall ?_⟩
  intro n P f g hs _ t c hc E
  have hl : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n,
      moment (g ∘ P.drop) xs ^ c = moment (f ∘ P.drop) xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hc'
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (signed (P := P) hs d ⟨c,⟨t,hd,hc⟩,hc'⟩ xs).symm
  rw [Dense.distance,Cycles.observed_eq E hl,sub_self,abs_zero,zero_div]
  have : 0 < b := by linarith
  positivity

theorem sparse_lower_one (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : 1 ≤ b) (hw : Mixed.PrefixSmall W (adjust α (Real.sqrt a*b))) :
    Lower α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b))) (Joint.sparse W Q b) := by
  have hp : 0 < b := by linarith
  have ht : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha'
  have hb' : 1 ≤ Real.sqrt a*b := one_le_mul_of_one_le_of_one_le ht (by linarith)
  apply lower ha hl hb' _ (doubled hw)
  intro v hv
  have hv' := zero_lt_one.trans_le (hb'.trans hv.le)
  obtain ⟨D,hD,hd⟩ := hw
  filter_upwards [hd,Joint.overhead hq ha' hp hD hv] with n hn hh
  intro f g hs h t c hc E hE
  rw [Dense.distance,abs_sub_comm]
  by_cases hu : 0 < c ∧ (adjust α (Real.sqrt a*b))^2 < 2^(c+1)
  · exact Mixed.coherent_bound hp hv' h hc E
      (Cycles.Budget.weaken hE.bound (hh t (hn t c hc hu.1 hu.2)))
  have h' : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hx
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨c,⟨t,hd,hc⟩,hx,le_of_not_gt fun h => hu ⟨hx,h⟩⟩ xs)
  rw [Cycles.observed_eq E h',sub_self,abs_zero,zero_div]
  positivity

theorem sparse_lower (ha : 0 < α) (hl : α ≤ 1) (hq : Sparsify.Geometric Q a)
    (ha' : 1 ≤ a) (hb : 2 ≤ b) (hw : Mixed.PrefixSmall W (adjust α (Real.sqrt a*b))) :
    Lower α (Mixed.admitted (Mixed.doubled W) (adjust α (Real.sqrt a*b))) (Joint.sparse W Q b) :=
  sparse_lower_one ha hl hq ha' (by linarith) hw

end Coherent.Quotients.Fusion

end QGCT.Masking
