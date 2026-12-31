module

public import QGCT.Swap.Growth
public import QGCT.Relay.Observer

/-!
# The swap response of a classical label with bounded quantum assistance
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

open PolynomialPanel Filter
variable {a : Move} {b : Bool} {S : Finset (BitString d)} {t e : ℕ}

def resources (f : Word → Bool) (n t : ℕ) :=
  ∀ b, ∃ (Z : Type) (_ : Fintype Z) (D : Sight.Process (BitString n) Z),
    D.steps ≤ t ∧ Relay.Accurate f b D

theorem pair_budget (hd : 0 < d) (hp : ∀ v ∈ S, Pair f v a b)
    (h : resources f (length d) t) : S.card ≤ 36*t^2 := by
  by_cases hS : S.Nonempty
  · obtain ⟨v,hv⟩ := hS
    let i := (Fintype.equivFin (↥S)).symm
    let C : Relay.Cloud f (length d) (Fintype.card (↥S)) :=
      ⟨word v (neg a),fun j => word (i j).val (pos a),word_length hd _ (lanes a).2,
      fun _ => word_length hd _ (lanes a).1,(hp _ hv).2.1,
      fun j => (hp _ (i j).property).1,fun j =>
        (hp _ (i j).property).2.2.1.trans (hp _ hv).2.2.2.symm,
      fun _ _ _ hu hw => i.injective (Subtype.ext (orthogonal hu hw))⟩
    obtain ⟨Z,inst,D,ht,hs⟩ := h (f C.base)
    simpa only [Fintype.card_coe] using
      (C.energy D hs).trans (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left ht 2))
  simp [not_nonempty_iff_eq_empty.mp hS]

theorem error_budget (hd : 0 < d) (h : resources f (length d) t) :
    (errors f d).card ≤ 216*t^2 := by
  by_contra! hn
  have he : 6*(36*t^2) + (∅ : Finset Word).card < (errors f d).card := by
    simpa only [card_empty,Nat.add_zero,←Nat.mul_assoc] using hn
  obtain ⟨a,b,S,ht,_,hp⟩ := count hd he
  exact ht.not_ge (pair_budget hd hp h)

theorem tradeoff (hk : Threshold (response f) (length d) k) (hd : k+2*r < d)
    (h : resources f (length d) t) : (ball d r).card ≤ 216*t^2 :=
  (error_bound hk hd).trans (error_budget (by omega) h)

theorem assisted (ha : Relay.Assisted f e) :
    ∀ᶠ d : ℕ in atTop, ∀ k, Threshold (response f) (length d) k → d ≤ k+4*e+2 := by
  filter_upwards [plenty 216 (e*2)] with d hh
  intro k hk
  by_contra! hn
  rw [pow_mul] at hh
  exact hh.not_ge (tradeoff hk (by omega) (ha _))
end QGCT.Swap
