module

public import QGCT.Gap.GuardMaskAny

/-!
# Local gap witnesses around every resilient reference

On any fewer than 2^r explicitly queried rows there
remains an indistinguishable completion whose additive
gap is higher by at least m/2 minus five. This includes
all adaptive observations on the original table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}


open QGCT.Gap.PairTests.Isolation.Xor (Observer expected yes)
variable {α Ω : Type} [Fintype Ω] {δ ε : ℝ}

theorem near_distance (h : Wire n) (a : BitString r) (m : ℕ) :
    Xor.distance (near h a m) (center h r m) = 2^n * 26^m := by
  have he : 26^m = Xor.rejected (chain (miss a) m) := by
    rw [Xor.rejected_chain,rejected,mul_one]
  have hc : 2^n = (univ : Finset (BitString n)).card := by simp [BitString]
  rw [he,hc,Xor.distance,Xor.rejected,← card_product]
  apply card_bij (fun x _ => (front x,rear x))
  · intro x hx
    cases hh : h (front (n:=n) (m:=r+7*m) x) <;>
      simpa [near,center,baseTable,changeTable,hh] using hx
  · intro x _ y _ he
    exact (append_self x).symm.trans
      ((congrArg (fun z => Fin.append z.1 z.2) he).trans (append_self y))
  rintro ⟨u,v⟩ hv
  refine ⟨Fin.append u v,?_,by simp⟩
  cases hh : h u <;> simpa [near,center,baseTable,changeTable,hh] using hv

theorem distinguished (hh : Resilient d h) (O : Observer (n+(r+7*m)) d α) :
    #{a : BitString r | O.run (near h a m) ≠ O.run (center h r m)} ≤
      (O.trace (center h r m)).card := by
  let T := O.trace (center h r m)
  apply le_trans _ (card_image_le (s:=T) (f:=Xor.old r m ∘ rear))
  apply card_le_card
  intro a ha
  by_contra hn
  apply (mem_filter.mp ha).2
  apply O.same (near_profile hh _ _)
  exact fun x hx => near_outside (fun he => hn (mem_image.mpr ⟨x,hx,he⟩))

theorem Resilient.varies (hh : Resilient d h) : ¬Static h := by
  obtain ⟨e,_,he,_⟩ := balanced_iff.mp (hh ∅ (by simp))
  rintro ⟨b,rfl⟩
  simpa using congrFun he (ground n)

theorem local_gap (hh : Resilient d h) (hr : 0 < r) (O : Observer (n+(r+7*m)) d α)
    (ht : (O.trace (center h r m)).card < 2^r) :
    ∃ f, O.run f = O.run (center h r m) ∧ Xor.Profiled d f (center h r m) ∧
      Xor.distance f (center h r m) = 2^n * 26^m ∧
      Xor.saving (center h r m) + m/2 ≤ Xor.saving f + 5 ∧
      maximumPrice {center h r m} + r + 7*m ≤ maximumPrice {f} ∧
      poolCost {center h r m} + r + 11*m ≤ poolCost {f} + 1 := by
  have hx : ∃ a : BitString r, O.run (near h a m) = O.run (center h r m) := by
    by_contra! hn
    have hl : 2^r ≤ (O.trace (center h r m)).card := by
      simpa [hn,BitString] using distinguished hh O
    omega
  obtain ⟨a,ha⟩ := hx
  exact ⟨_,ha,near_profile hh _ _,near_distance _ _ _,near_gap hh.varies hr _ _,
    (near_price hh.varies hr _ _).1,(near_cost hh.varies hr _ _).1⟩

theorem local_randomized (hh : Resilient d h)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (O : Ω → Observer (n+(r+7*m)) d α)
    (hs : ∀ a : BitString r, δ ≤ ∑ i,
      if (O i).run (near h a m) ≠ (O i).run (center h r m) then w i else 0) :
    (2:ℝ)^r * δ ≤ expected w O (center h r m) := by
  have h₀ := sum_le_sum (s:=univ) (fun a _ => hs a)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card (BitString r) = 2^r by simp [BitString],
    sum_comm] at h₀
  push_cast at h₀
  apply h₀.trans
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast distinguished hh (O i)) (hw i)

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
