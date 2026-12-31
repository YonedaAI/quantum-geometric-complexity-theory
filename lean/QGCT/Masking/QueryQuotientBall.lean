module

public import QGCT.Masking.QueryQuotientPlace
public import QGCT.Masking.QueryDenseShell

/-!
# Large balls with a common reference, in the ambient space or a quotient

Counting the family in the full ambient space after padding also
protects the lower bounds against arbitrary extra ambient edits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

variable {α a b v' : ℝ} {D : ℕ → ℕ}

open QGCT.Voting

def around (g : BooleanFunction n) (d c : ℕ) (ε : ℝ) :=
  {f | ∀ t ≤ d, Near f g c t ε}

def Large (n m d c s r : ℕ) (ε : ℝ) :=
  ∃ g : BooleanFunction n, Tree m 0 g ∧ size g ≤ s ∧
    2^r ≤ (around g d c ε).ncard

theorem Large.ambient (hm : m ≤ n) (hr : r ≤ 2^n)
    (he : (c+1:ℝ)*2*d*r ≤ ε*2^n) :
    Large n m d (c+1) 1 r ε := by
  refine ⟨Noise.emptyTable n,⟨(chart_of_le hm).some,fun _ _ _ => rfl⟩,zero_size _,
    (Noise.edits_card (Noise.emptyTable n) hr).trans (Set.ncard_mono ?_)⟩
  exact fun _ h _ ht => edits ht h he

theorem Chart.inj (P : Chart n m) :
    Function.Injective (fun f : BooleanFunction m => f ∘ P.drop) := by
  intro f g hh
  funext x
  simpa only [Function.comp_apply,P.section_id] using congrFun hh (P.lift x)

def allowance (n m d : ℕ) := m*(6*(n+1)) + Oscillation.cost m d

theorem Large.quotient (hm : m ≤ n) (hr : (r:ℝ) ≤ Oscillation.scale m 1)
    (he : 0 ≤ ε)
    (hw : ((Oscillation.weight m d c:ℝ)*r)^2 ≤ ε^2*((2:ℝ)^m)^(c+2)) :
    Large n m d (c+1) (allowance n m d) r ε := by
  obtain ⟨P⟩ := chart_of_le hm
  obtain ⟨g,hg,hG⟩ := Oscillation.reference m d
  have hr' : r ≤ 2^m := by
    have hh := (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2).trans_eq (Oscillation.scale_one_sq m)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans (by exact_mod_cast hh)
  refine ⟨g ∘ P.drop,⟨P,fun _ _ h => congrArg g h⟩,
    (gate.comp _ P.down g).trans (Nat.add_le_add_left hg _),?_⟩
  have hi := Noise.edits_card g hr'
  rw [← Set.ncard_image_of_injective _ P.inj] at hi
  apply hi.trans
  apply Set.ncard_mono
  rintro _ ⟨f,hf,rfl⟩ t ht
  rw [P.near_iff]
  exact lift_estimate he hw (hG.close ht hf hr c)

theorem Large.strong (h : Large n m d c t r ε) (hw : (Dense.weak n v').ncard < 2^r) :
    ∃ g f : BooleanFunction n, Tree m 0 g ∧ size g ≤ t ∧ f ∈ around g d c ε ∧
      Dense.Strong f v' := by
  obtain ⟨g,hg,hc,hs⟩ := h
  by_contra hh
  apply hw.not_ge
  apply hs.trans
  apply Set.ncard_mono
  exact fun f hf hu => hh ⟨g,f,hg,hc,hf,hu⟩

end Coherent.Quotients

end QGCT.Masking
