module

public import QGCT.Masking.QuerySignalBridge

/-!
# Circuit and singleton costs after independent leaf repairs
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

theorem repaired_cost (he : Noise.edits f g ≤ q) (hg : R g ≤ s)
    (hn : n≤x) (hq : q≤x) (hr : Regular R) (ht : @R = @size ∨ @R = @batchSize) :
    R f ≤ repairCost x x 0 s := by
  have hh : Aligned q 0 f g := ⟨g,⟨origin n,by funext u; simp [shift_origin]⟩,he⟩
  exact (hh.cost hg hr ht).trans (repairCost_mono hn hq le_rfl)

def bridgeCost (x y : ℕ) : ℕ → ℕ → ℕ
  | 0,s => repairCost x x 0
      (chartCost x + reconstruction x y (chartCost x + repairCost x x 0 s))
  | r+1,s => 1+x*(bridgeCost x y r (2*(x+s)+4)+6)

theorem bridgeCost_poly (r : ℕ) (hB : PolynomiallyBounded B) :
    PolynomiallyBounded (fun x => bridgeCost x (ceiling x 1) r (B x)) := by
  induction r generalizing B with
  | zero =>
    simp only [bridgeCost,repairCost,chartCost,reconstruction,Game.samples,ceiling]
    fun_prop
  | succ r ih =>
    have ht := ih (B := fun x => 2*(x+B x)+4) (by fun_prop)
    simp only [bridgeCost]
    fun_prop

theorem Bridge.cost (h : Bridge q m k r f g) (hy : 0<y) (hc : Resolves m y k)
    (hm : m ≤ n) (hn : n ≤ x) (hq : q ≤ x) (hg : R g ≤ s)
    (hr : Regular R) (ht : @R = @size ∨ @R = @batchSize) :
    R f ≤ bridgeCost x y r s := by
  induction r generalizing f g s with
  | zero =>
    obtain ⟨P,u,v,hu,hv,hf,hg',he⟩ := h
    have hb := repaired_cost (by rw [edits_comm]; exact hg' : Noise.edits v g ≤ q)
      hg hn hq hr ht
    have hw : R (v ∘ P.lift) ≤ chartCost x + repairCost x x 0 s := by
      apply (hr.comp _ P.up _).trans
      exact Nat.add_le_add (by unfold chartCost; gcongr; exact hm.trans hn) hb
    have hx : R (u ∘ P.lift) ≤ reconstruction m y (R (v ∘ P.lift)) := by
      rcases ht with rfl|rfl
      · exact he.size_le hy hc
      exact he.batchSize_le hy hc
    rw [bridgeCost]
    apply repaired_cost hf _ hn hq hr ht
    have hk := hr.comp _ P.down (u ∘ P.lift)
    rw [hu.rep] at hk
    apply hk.trans
    apply Nat.add_le_add _ (hx.trans _)
    · unfold chartCost
      gcongr
      exact hm.trans hn
    have hl := hm.trans hn
    unfold reconstruction Game.samples
    gcongr
  | succ r ih =>
    rw [bridgeCost]
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
    apply hr.integrate
    intro i
    apply ih (h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
    exact (hr.step _ _).trans (by gcongr)

theorem Bridge.both (h : Bridge q m k r f g) (hy : 0<y) (hc : Resolves m y k)
    (hm : m ≤ n) (hn : n ≤ x) (hq : q ≤ x) :
    PairBound f g x (bridgeCost x y r x) :=
  ⟨fun hg => h.cost hy hc hm hn hq hg gate (.inl rfl),
    fun hg => h.cost hy hc hm hn hq hg price (.inr rfl),
    fun hf => h.symm.cost hy hc hm hn hq hf gate (.inl rfl),
    fun hf => h.symm.cost hy hc hm hn hq hf price (.inr rfl)⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
