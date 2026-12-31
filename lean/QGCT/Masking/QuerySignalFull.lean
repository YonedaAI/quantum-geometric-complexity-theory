module

public import QGCT.Masking.QuerySignalSupport

/-!
# Arithmetic and arbitrary coherent tests after structural certification

In an unrestricted experiment the supported comparison can be used at
an arbitrarily large geometric support base, fixed at each power.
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

theorem after_full (ha : 0 < α) (hl : α ≤ 1) (hb : (2:ℝ)^α ≤ b) (hp : 0 < c)
    (hc : Certifies α C) :
    Transfer α (Joint.orders (Mixed.doubled W) c) (pair C (Joint.full W b)) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have ht : 1 ≤ (2:ℝ)^α := Real.one_le_rpow (by norm_num) ha.le
  have hu : 1 ≤ rate α (c+1) := one_le_pow₀ ht
  have he : rate α (c+1) ≤ rate α (c+1)*b^2 :=
    le_mul_of_one_le_right (zero_le_one.trans hu) (one_le_pow₀ (ht.trans hb))
  apply (after_support (W := W) ha hl (Sparsify.geometric_bits hu) hb he hc).weaken
    (fun _ => Set.Subset.rfl)
  exact fun _ _ _ h => ⟨h.1,fun t c hw E _ => h.2 t c hw E⟩

theorem Conditional.unrestricted (ha : 0 < α) (hl : α ≤ 1) (hb : (2:ℝ)^α ≤ b)
    (hw : ∀ n t, ∀ c ∈ W n t, c ≤ j) :
    Conditional α (Joint.active W) (Joint.full W b) := by
  refine ⟨fun _ hc => ?_,?_⟩
  · apply (Transfer.low (W := Mixed.doubled W) (j := j)
      (fun _ hp _ => after_full ha hl hb hp hc)).weaken _ (fun _ _ _ hh => hh)
    rintro n d ⟨c,⟨t,ht,hc⟩,hp⟩
    exact ⟨c,hp,hw n t c hc,t,ht,hc⟩
  have hv : 0 < b := (by positivity : 0 < (2:ℝ)^α).trans_le hb
  refine ⟨2,by norm_num,fun _ => 0,by fun_prop,Eventually.of_forall ?_⟩
  intro n P f g hs _ t c hc E
  have hu : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n,
      moment (g ∘ P.drop) xs ^ c = moment (f ∘ P.drop) xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (signed (P := P) hs d ⟨c,⟨t,hd,hc⟩,hp⟩ xs).symm
  rw [Dense.distance,Cycles.observed_eq E hu,sub_self,abs_zero,zero_div]
  positivity

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

theorem Conditional.arithmetic {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (Y : ℕ → ℕ → Set (Place K))
    (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (hw : Mixed.high_capped (Mixed.cycles H Y) (adjust α b)) :
    Conditional α (Mixed.visible H Y (adjust α b)) (Mixed.places h s t Y b) := by
  rw [Mixed.places_eq h s t Y (by linarith : 0 < b),Mixed.visible_eq]
  exact Conditional.entries ha hl hb hw

end Coherent.Quotients.Fusion

end QGCT.Masking
