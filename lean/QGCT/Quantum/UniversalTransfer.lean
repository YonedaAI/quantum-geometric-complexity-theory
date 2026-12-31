module

public import QGCT.Quantum.UniversalTrack

/-!
# Preservation of the nonlinear joint entropy obstruction under extensions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

open QGCT.Quantum.Nonlinear

variable {D : Circuit signature n 1} {J : Type} {f : BooleanFunction n} {T : Test f J}

lemma Tracks.entropy [Fintype J] {e : Fin C.size ↪ Fin D.size}
    (h : Tracks C.program D.program e) {H : Finset (Fin C.size)} {H' : Finset (Fin D.size)}
    (hs : ∀ g ∈ H, e g ∈ H') (he : EntropyAtMost (vector T D H') k) :
    EntropyAtMost (vector T C H) k := by
  apply he.trans
  apply Nat.mul_le_mul_left
  apply prod_le_prod
  intro x _
  apply card_le_card
  intro y hy
  have hv := cell_iff.mp hy
  apply cell_iff.mpr
  funext g
  have hu := congrFun hv ⟨e g,hs _ g.property⟩
  change T.signal D (e g) y = T.signal D (e g) x at hu
  rw [h.signal] at hu
  exact hu

open QGCT.Quantum.CounterEntropy

theorem transfer_strong {C D : Circuit signature (m*m) 1} (h : Extends C.program D.program)
    {G : Grid m} (hs : Strong C G) : Strong D G := by
  obtain ⟨e,hg⟩ := h.tracks
  intro H' he
  let H := univ.filter fun g => e g ∈ H'
  have hh : EntropyAtMost (vector G.test C H) (scale m) :=
    hg.entropy (fun _ t => (mem_filter.mp t).2) ((entropy_iff _ _).mpr he)
  obtain ⟨h₁,h₂,_⟩ := hs H ((entropy_iff _ _).mp hh)
  have hm (g) (e' : g ∈ high G.test C (scale m) \ H) :
      e g ∈ high G.test D (scale m) \ H' :=
    mem_sdiff.mpr ⟨hg.high (mem_sdiff.mp e').1,fun a =>
      (mem_sdiff.mp e').2 (mem_filter.mpr ⟨mem_univ _,a⟩)⟩
  have hc := h₂.trans_le (card_le_card_of_injOn e hm e.injective.injOn)
  refine ⟨lt_of_not_ge ?_,hc,(Nat.mul_le_mul_right _ hc).trans (high_charge _ _ _ _)⟩
  intro h'
  exact h₁.not_ge ((entropy_iff _ _).mp (hg.entropy hm ((entropy_iff _ _).mpr h')))


end QGCT.Quantum.Universal
