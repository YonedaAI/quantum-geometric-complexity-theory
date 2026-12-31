module

public import QGCT.Swap.Exact

/-!
# Optimal panel degree with disjoint deletion failures and quantum costs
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
variable {E : Finset Word} {g : Word → Bool} {answer : Bool → Bool} {h : ℕ}

theorem colliding (v : BitString d) (hv : v ∈ collisions f d) :
    ∃ m : Move × Bool, Pair f v m.1 m.2 := by
  obtain ⟨a,b,hp⟩ := (mem_filter.mp hv).2
  exact ⟨(a,b),hp⟩

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {v : Langlands.Arithmetic.Place K} {D : Type*} [PseudoMetricSpace D]


theorem optimal_transfer (hv : Odd (Langlands.Arithmetic.degree v)) (u w : D)
    (hk : Cost f d k) (hd : k+(k-1)+2*r < d)
    (hm : 6*(2^h-1) + E.card < (ball d r).card)
    (hg : ∀ x, x.length = length d → x ∉ E → g x = answer (f x)) :
    ∃ (a : Move) (b : Bool) (S : Finset (BitString d)),
      S.card = 2^h ∧ S ⊆ clean (collisions f d) E ∧
      (∀ j ∈ S, Pair f j a b ∧ Pair g j a (answer b)) ∧
      Joint.Pressure K p v u w f (length d) b h ∧
      Joint.Pressure K p v u w g (length d) (answer b) h ∧
      (Calibrated {x | g x = true} → Faults g a (answer b) S E) :=
  payload K p hv u w (by omega) colliding (hm.trans_le (many hk hd)) hg
end QGCT.Swap
