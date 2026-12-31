module

public import QGCT.Masking.QueryProfileAmbient

/-!
# Equivalent descriptions of the recognition threshold

The same condition controls circuit size, price, the two counting
questions and the absence of robust obstructions. A polynomial window
of tests below inverse ambient precision is equivalent here to an empty
set of usable orders.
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

structure Classification (α : ℝ) (A : ℕ → ℕ) (r : ℕ) (M : Magnitude.Tests) (P : Prop) : Prop where
  gates : Retains size α A r M ↔ P
  prices : Retains batchSize α A r M ↔ P
  entropy : Entropy α r A M ↔ P
  packing : Packing α A M ↔ P
  gaps : Obstruction α r A M ↔ ¬ P

theorem Classification.iff {P Q : Prop} (h : Classification α A r M P) (he : P ↔ Q) :
    Classification α A r M Q :=
  ⟨h.gates.trans he,h.prices.trans he,h.entropy.trans he,h.packing.trans he,h.gaps.trans he.not⟩

theorem Profile.classify (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (r : ℕ) :
    Classification α A r M (Fits A (load U)) :=
  ⟨(h.hierarchy ha hl hA r).1,(h.hierarchy ha hl hA r).2,
    (h.entropy ha hl hA r).1,(h.entropy ha hl hA r).2,h.obstruction ha hl hA r⟩

theorem packing_of_retains (hA : Base A)
    (hr : Retains size α A r M ∨ Retains batchSize α A r M) : Packing α A M := by
  intro D hd
  obtain ⟨f,g,hg,hh,hf⟩ := hd.witness r
  have hp : Fits A (fun n => batchSize (f n)) := by
    rcases hr with hr|hr
    · exact ((hr f g hh).mpr (hA.poly hg)).price
    exact (hr f g hh).mpr (hA.poly hg).price
  have hn : Fits A id := hA.poly (by fun_prop)
  apply (hA.apply (hA.sum hn hp)
    (show PolynomiallyBounded (fun n => 289*(n+1)^3) by fun_prop)).weaken
  exact hf.mono fun _ hv => hv.trans (classExponent_le ..)

theorem load_empty : load (fun _ => ∅) = fun n => 2^n := by
  funext n
  have ht : extent ∅ n = 0 := by
    by_contra! hh
    obtain ⟨_,_,hx⟩ := Magnitude.attained (Nat.pos_of_ne_zero hh)
    exact hx.elim
  simp [load,Magnitude.depth,ht]

theorem Covered.classify (h : Covered W b M) (hl : α ≤ 1) (hw : Free.Window W)
    (hb : 0 < b) (he : b < 2) (hA : Base A) (r : ℕ) :
    Classification α A r M (Fits A (fun n => 2^n)) := by
  have hu : Transfer α (fun _ => ∅) M := by
    intro _
    exact ⟨fun _ => 0,by fun_prop,Eventually.of_forall fun _ _ h => h.elim⟩
  obtain ⟨D,hd,c,hc⟩ := h.packing hl hw hb he
  have hx (h : Fits A D) : Fits A (fun n => 2^n) :=
    (hA.apply h (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken hc
  have hp (h : Packing α A M) := hx (h D hd)
  have hv (h : Fits A (fun n => 2^n)) : Fits A (load (fun _ => ∅)) := load_empty.symm ▸ h
  exact ⟨⟨fun hr => hp (packing_of_retains hA (.inl hr)),
      fun hf => hu.retains hA (hv hf) r (.inl rfl)⟩,
    ⟨fun hr => hp (packing_of_retains hA (.inr hr)),
      fun hf => hu.retains hA (hv hf) r (.inr rfl)⟩,
    ⟨fun hr => hp (hr.packing hA),fun hf => hu.entropy hA (hv hf) r⟩,
    ⟨hp,fun hf => (hu.entropy hA (hv hf) r).packing hA⟩,
    ⟨fun ho hf => hu.no_obstruction hA (hv hf) r ho,fun hf => hd.obstruction hA (mt hx hf) r⟩⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
