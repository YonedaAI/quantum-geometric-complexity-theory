module

public import QGCT.Walsh.Scarcity
public import QGCT.Walsh.Frontier

/-!
# A joint Euclidean price and rank obstruction on the binary SAT language
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Factorization
open QGCT.Consistency.Panel (checked)
variable {A : Board d} {B θ : ℝ} {g : Word → Bool} {b : Bool} {E : Finset Word}
variable (K : Type*) [Field K] [Fintype K] (l : ℕ) [Fact l.Prime] [CharP K l]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]

theorem priced (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (hb : Budget A B) (hθ : θ ≤ 1)
    (h : (2:ℝ)^d * (credit A.rank B θ (2^d) + E.card + 2^r) +
       loss A (signs f d p q b) univ ≤ ((2:ℝ)^d)^2)
    (hr : 2*2^r ≤ 2^d) (he : sameAt f g E (width d p q)) :
    (∃ C : Cloud g (width d p q) (2^r),
        Joint.Pressure K l v u w g (width d p q) (g C.base) r) ∧
      ∃ S : Finset (BitString d), S.card = 2^r ∧
        Conflicts g E p q b S ∧ Genuine (checked g) E p q b S := by
  have ha : Scarce f d p q b (E.card+2^r) :=
    scarce hb hθ (by push_cast; rwa [←add_assoc])
  obtain ⟨C⟩ := ha.supports hr he
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq ha.reports
  refine ⟨⟨C,Joint.pressure K l hv C⟩,S,hc,conflicts (fun _ hy => (simultaneous (hs hy) he).1),?_⟩
  choose! X Y Z hh using fun a ha => (simultaneous (hs (show a ∈ S from ha)) he).2
  exact ⟨X,Y,Z,hh,fun i hi j hj hne => (hh i hi).1.disjoint (hh j hj).1 hne⟩

theorem rank_price (ho : resources f (width d p q) t) (ht : 72*t^2 < 2^d)
    (hb : Budget A B) (hθ : θ ≤ 1) (b : Bool) :
    ((2:ℝ)^d)^2 ≤ (2:ℝ)^d * (credit A.rank B θ (2^d) + 36*(t:ℝ)^2) +
      loss A (signs f d p q b) univ := by
  obtain ⟨c,hc,he⟩ := forced ho ht
  let S := keep f d p q c
  have hh := uniform hb hθ (c ^^ b) S
  rw [loss_eq A _ (signs f d p q b) _ (fun j hj i => (block hc b hj i).symm)] at hh
  have hu := hh.trans (add_le_add_right (loss_mono _ _ (subset_univ _)) _)
  have hk : (2:ℝ)^d ≤ S.card + 36*(t:ℝ)^2 := by
    have htot := total f d p q c
    exact_mod_cast (show 2^d ≤ (keep f d p q c).card + 36*t^2 by omega)
  nlinarith only [hu,mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 2^d)]
end QGCT.Walsh
