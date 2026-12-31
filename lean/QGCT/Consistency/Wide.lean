module

public import QGCT.Consistency.Forward

/-!
# A lower bound with arbitrary output decoding

For N selected coordinates and c visible signals, the shared
gate cost is at least (2 + 1/(2r+15)) times N−c. Neither the
visible signals nor the decoder have to obey a separate size
bound. The decoder is completely free.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


variable {t : Fin n → Finset (Node n)}

theorem simultaneous (hf : Produces D O) (h' : Sees O f) (ho : O.Nonempty)
    (ht : ∀ i ∈ B, Triple D i (t i)) (hc : Compatible r t B)
    (hs : Survives f A r) (hb : B ⊆ A) :
    2*A.card+B.card ≤ D.card + 2*O.card := by
  choose! w hw using fun i hi => (ht i hi).force
  let τ := setBits B w
  have hu : B.biUnion t ⊆ lost D τ := by
    intro g hg
    obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
    exact hw i hi τ (fun _ => ite_eq_left hi) hg
  have hn : (B.biUnion t).card = 3*B.card := by
    rw [card_biUnion hc.2]
    exact (sum_congr rfl fun i hi => (ht i hi).size).trans (by simp [mul_comm])
  have := card_le_card hu
  let P := O.image fun v => v ∘ τ
  have hP : Produces (project D τ) P := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact restrict (hf b hb) B w
  have hQ : Sees P (f ∘ τ) := fun x y he =>
    h' _ _ fun v hv => he _ (mem_image_of_mem _ hv)
  have : P.card ≤ O.card := card_image_le
  have : 2*(A \ B).card ≤ (project D τ).card + 2*P.card :=
    residual hP hQ (hs B hb hc.1 w) (ho.image _)
  have := project_card D τ
  have := card_sdiff_add_card_eq_card hb
  omega


def rate (r : ℕ) := 2*r+15

theorem ratio (hd : Core D O) (hv : Sees O f)
    (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*rate r+1)*A.card ≤ rate r * D.card + (2*rate r+1)*O.card := by
  let E := A.filter fun i => Eligible D O i
  let B := E.filter fun i => ∃ T, Triple D i T
  have he : E ⊆ A := filter_subset _ _
  have hb : B ⊆ E := filter_subset _ _
  have ht : ∀ i ∈ B, ∃ T, CenteredTriple D i T := by
    intro i hi
    obtain ⟨_,T,hT⟩ := mem_filter.mp hi
    exact center hT
  choose! t ht using ht
  obtain ⟨C,hc,hg,h₀⟩ := forward hd ht r
  have h₁ := simultaneous hd.live hv (hv.nonempty hp.pairs hn)
    (fun i hi => (ht i (hc hi)).triple) hg hs ((hc.trans hb).trans he)
  let _ : Inhabited (Node n) := ⟨.flip (fun _ => false)⟩
  have h : ∀ i ∈ E \ B, ∃ g h, Chain D O f i g h := by
    intro i hi
    obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
    exact (classify hd hv (mem_filter.mp hi).2 (hp.pairs.alive hn (he hi))).resolve_left
      (fun h => hne (mem_filter.mpr ⟨hi,h⟩))
  choose! G H h using h
  have h₂ := exceptional hd hv hp hn (sdiff_subset.trans he) G H h
  have h₃ := card_sdiff_add_card_eq_card hb
  have h₄ : A.card ≤ E.card + O.card := by
    have he' := card_filter_add_card_filter_not (s := A) (Eligible D O)
    have := exempt hd hv hp hn
    exact he'.symm.trans_le (Nat.add_le_add_left this _)
  unfold rate
  nlinarith only [Nat.mul_le_mul_left (r+7) h₁,h₂,h₃,h₄,h₀]

theorem semantic (hf : Produces D O) (hv : Sees O f)
    (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*rate r+1)*A.card ≤ rate r * D.card + (2*rate r+1)*O.card := by
  obtain ⟨T,ht,h⟩ := hf.core
  exact (ratio h hv hp hs hn).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_le_card ht)) _)

theorem program (p : Program signature n k) (hf : ∀ v ∈ O, v ∈ available interpretation p)
    (hv : Sees O f) (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*rate r+1)*A.card ≤ rate r * p.cost paid + (2*rate r+1)*O.card := by
  obtain ⟨D,hd,h⟩ := program_span p
  exact (semantic (D := D) (fun v h => hd (hf v h)) hv hp hs hn).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

end QGCT.Consistency.Pruning.Observer
