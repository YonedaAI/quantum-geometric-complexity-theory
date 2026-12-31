module

public import QGCT.Quantum.SatRouteSelector
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork

/-!
# The tagged test inside any unit-clause network with its internal graph unchanged
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

variable {R : Type} [CommRing R]
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

/-- The active formulas and the inactive padding are all unit clauses. -/
def UnitTable (N : OpenBitNetwork R (Fin L) V E) :=
  ∀ x : BitString L, Valid x →
    N.contraction x = if Prefix.sat.language.slice L x then 1 else 0

theorem restrict_apart {N : OpenBitNetwork R (Fin L) V E}
    (ht : N.Trivalent) (hc : UnitTable N) (hL : width n b + 190 ≤ L) :
    ∃ M : OpenBitNetwork R (Raw n b) V E, M.toMultigraph = N.toMultigraph ∧ M.Trivalent ∧
      ∀ x, M.contraction x = if Apart x then 1 else 0 := by
  obtain ⟨e,p,hp⟩ := pin_apart hL
  obtain ⟨M,hg,_,hm,_,he⟩ := N.exists_pin ht e p
  refine ⟨M,hg,hm,fun x => ?_⟩
  rw [he,hc _ (hp x).1]
  exact if_congr (hp x).2 rfl rfl

def need (h : ℕ) := width (2^h) (h+h+1) + 190

/-- The same vertices and internal edges suffice. No contraction
is charged for the selectors. Their unary weights are absorbed at
the incident vertices. -/
theorem restrict_tagged {N : OpenBitNetwork R (Fin L) V E}
    (ht : N.Trivalent) (hc : UnitTable N) (hL : need h ≤ L) :
    ∃ M : OpenBitNetwork R (RoutingBit h) V E, M.toMultigraph = N.toMultigraph ∧
      M.Trivalent ∧ M.volume + L = N.volume + 3*2^h*h ∧
      ∀ z, M.contraction z = if TaggedPermutation z then 1 else 0 := by
  obtain ⟨D,hg,hd,he⟩ := restrict_apart ht hc (show width (2^h) (h+h+1) + 190 ≤ L from hL)
  obtain ⟨P,hp,_,ht',_,he'⟩ := D.exists_pin hd (place h) (background h)
  let legs : RoutingBit h ⊕ Row h ≃ Ports h := Equiv.refl _
  refine ⟨P.cap legs weight,?_,ht'.cap _ _,?_,fun z => ?_⟩
  · rw [OpenBitNetwork.toMultigraph_cap,hp,hg]
  · simp only [OpenBitNetwork.volume,Nat.card_eq_fintype_card,Fintype.card_fin,card_routingBit]
    omega
  rw [OpenBitNetwork.contraction_cap]
  refine Eq.trans (sum_congr ?_ fun s _ => ?_) (signed z R)
  · exact congrArg (fun inst => @Finset.univ _ inst) (Subsingleton.elim _ _)
  rw [he',he]
  rfl

variable {σ : Signature} {C : Circuit σ L 1} {B : Interpretation σ Bool}

/-- Correctness is required only on valid unit-clause encodings. -/
def UnitCircuit (C : Circuit σ L 1) (B : Interpretation σ Bool) :=
  ∀ x : BitString L, Valid x → C.eval B x 0 = Prefix.sat.language.slice L x

theorem compiled (hf : C.FanInAtMost 2) (hc : UnitCircuit C B)
    (hL : need h ≤ L) (R : Type) [CommRing R] :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork R (RoutingBit h) V E), M.Trivalent ∧
        M.volume ≤ L + 3*2^h*h + 8*C.size + 5 ∧
        ∀ z, M.contraction z = if TaggedPermutation z then 1 else 0 := by
  obtain ⟨V,E,hv,he,hd,N,ht,hw,hN⟩ := Compiler.exists_trivalent_openBitNetwork C B R hf
  have hu : UnitTable N := fun x hx => by rw [hN,hc x hx]
  obtain ⟨M,_,hm,hs,hm'⟩ := restrict_tagged ht hu hL
  exact ⟨V,E,hv,he,hd,M,hm,by omega,hm'⟩

end QGCT.Quantum.SatRoute
