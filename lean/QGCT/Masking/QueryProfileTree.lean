module

public import QGCT.Masking.QueryProfileBase

/-!
# Finite reconstruction cost on a shared tree

Linear changes of coordinates and integration across input directions
add only polynomial overhead at each of the fixed number of levels.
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

def chartCost (x : ℕ) := x*(6*(x+1))

def treeCost (x c u : ℕ) : ℕ → ℕ → ℕ
  | 0, s => chartCost x + bill x c u (chartCost x + s)
  | r+1, s => 1+x*(treeCost x c u r (2*(x+s)+4)+6)

theorem treeCost_poly (p c r : ℕ) (hF : PolynomiallyBounded F) :
    PolynomiallyBounded (fun x => treeCost x c (ceiling x p) r (F x)) := by
  induction r generalizing F with
  | zero =>
    simp only [treeCost,chartCost,bill,Cycles.paid,reconstruction,Game.samples,ceiling]
    fun_prop
  | succ r ih =>
    have hh := ih (F := fun x => 2*(x+F x)+4) (by fun_prop)
    simp only [treeCost]
    fun_prop

abbrev Test := ∀ n : ℕ, BooleanFunction n → BooleanFunction n → ℕ → Prop

structure Rule (Z : Test) : Prop where
  step : ∀ {n} {f g : BooleanFunction n} {t}, Z n f g t → ∀ a,
    Z n (Noise.diff f a) (Noise.diff g a) (t/2)
  descend : ∀ {n m} {f g : BooleanFunction n} {t} {P : Chart n m},
    Z n f g t → P.Fixed f → P.Fixed g → Z m (f ∘ P.lift) (g ∘ P.lift) t
  symm : ∀ {n} {f g : BooleanFunction n} {t}, Z n f g t → Z n g f t

def Leaf (Z : Test) (m c k u : ℕ) :=
  ∀ f g t, Z m f g t → k ≤ t →
    size f ≤ bill m c u (size g) ∧ batchSize f ≤ bill m c u (batchSize g)

theorem bill_mono (hm : m ≤ n) (hs : s ≤ x) : bill m c u s ≤ bill n c u x := by
  unfold bill Cycles.paid reconstruction Game.samples
  gcongr

variable {Z : Test}

theorem Rule.bound (h : Rule Z) (hd : Z n f g t) (hw : Shared m r f g)
    (hm : m ≤ n) (hn : n ≤ x) (ht : 2^r*k ≤ t) (hl : Leaf Z m c k u)
    (hg : R g ≤ s) (hr : Regular R) (he : @R = @size ∨ @R = @batchSize) :
    R f ≤ treeCost x c u r s := by
  induction r generalizing f g t s with
  | zero =>
    obtain ⟨P,hf,hg'⟩ := hw
    have hb : R (g ∘ P.lift) ≤ chartCost x+s := by
      apply (hr.comp _ P.up _).trans
      unfold chartCost
      gcongr
      exact hm.trans hn
    have hv := hl _ _ _ (h.descend hd hf hg') (by simpa using ht)
    have hu : R (f ∘ P.lift) ≤ bill m c u (R (g ∘ P.lift)) := by
      rcases he with rfl|rfl
      · exact hv.1
      exact hv.2
    have hc := hr.comp _ P.down (f ∘ P.lift)
    rw [hf.rep] at hc
    apply hc.trans
    rw [treeCost]
    apply Nat.add_le_add _ (hu.trans (bill_mono (hm.trans hn) hb))
    unfold chartCost
    gcongr
    exact hm.trans hn
  | succ r ih =>
    have ht' : 2^r*k ≤ t/2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      rwa [mul_right_comm,← pow_succ]
    rw [treeCost]
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
    apply hr.integrate
    intro i
    apply ih (h.step hd _) (hw _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) ht'
    exact (hr.step _ _).trans (by gcongr)

theorem Rule.both (h : Rule Z) (hd : Z n f g t) (hw : Shared m r f g)
    (hm : m ≤ n) (hn : n ≤ x) (ht : 2^r*k ≤ t) (hl : Leaf Z m c k u) :
    PairBound f g x (treeCost x c u r x) :=
  ⟨fun hg => h.bound hd hw hm hn ht hl hg gate (.inl rfl),
    fun hg => h.bound hd hw hm hn ht hl hg price (.inr rfl),
    fun hf => h.bound (h.symm hd) hw.symm hm hn ht hl hf gate (.inl rfl),
    fun hf => h.bound (h.symm hd) hw.symm hm hn ht hl hf price (.inr rfl)⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
