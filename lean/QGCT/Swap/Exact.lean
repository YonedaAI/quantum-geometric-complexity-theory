module

public import QGCT.Swap.TwoParts

/-!
# The exact threshold degree after arbitrary shared preprocessing on the panel
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel

theorem change_color {v : BitString d} {g : Word → Bool} (hf : Pattern f v) (hg : Pattern g v) :
    ∃ b, ∀ i, lane i → g (word v i) = (f (word v i) ^^ b) := by
  obtain ⟨a,h₁,h₂,h₄⟩ := hf
  obtain ⟨c,g₁,g₂,g₄⟩ := hg
  refine ⟨a ^^ c,fun i hi => ?_⟩
  rcases hi with rfl|rfl|rfl
  · rw [h₁,g₁]; cases a <;> cases c <;> decide
  · rw [h₂,g₂]; cases a <;> cases c <;> cases bitParity v <;> decide
  rw [h₄,g₄]; cases a <;> cases c <;> decide

theorem attain (hd : 0 < d) (hk : d < 2*k) :
    ∃ f, Threshold f (length d) k ∧ ∀ v : BitString d, Pattern f v := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin d)))
    (show d/2 ≤ (univ : Finset (Fin d)).card by simp;omega)
  let P := sampling hd
  exact ⟨_,P.classifier S (by omega) (by rw [card_compl,Fintype.card_fin];omega),
    P.pattern S⟩

theorem optimal (hd : 0 < d) (hf : ∀ v : BitString d, Pattern f v) :
    Cost f d k ↔ d < 2*k := by
  refine ⟨fun h => required h hd hf,fun hk => ?_⟩
  obtain ⟨g,ht,hg⟩ := attain hd hk
  exact ⟨g,ht,fun v => change_color (hf v) (hg v)⟩

theorem sharp (hd : 0 < d) :
    (∃ f, Threshold f (length d) k ∧ collisions f d = ∅) ↔ d < 2*k := by
  constructor
  · rintro ⟨f,h,hf⟩
    exact required (plain h) hd (fun v => (valid hd).mp (by simp [hf]))
  intro hk
  obtain ⟨f,h,hf⟩ := attain hd hk
  exact ⟨f,h,eq_empty_of_forall_notMem fun v => (valid hd).mpr (hf v)⟩

theorem free_order (hd : 0 < d) (hf : Free f (length d)) :
    Cost f d k ↔ d < 2*k := by
  apply optimal hd
  intro v
  apply (valid hd).mp
  intro he
  obtain ⟨a,b,hp⟩ := (mem_filter.mp he).2
  exact hf _ _ (word_length hd v (lanes a).1) hp.window
    ⟨hp.1,hp.2.1,hp.2.2.1.trans hp.2.2.2.symm⟩

theorem sat_degree (hd : 0 < d) (hf : ∀ x, x ∈ sat.language ↔ f x = true) :
    Cost f d k ↔ d < 2*k := free_order hd (proper hf _)
end QGCT.Swap
