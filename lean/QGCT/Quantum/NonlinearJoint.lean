module

public import QGCT.Quantum.NonlinearPricing

/-!
# Sensitivity remaining after arbitrary small joint projections are discarded
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


variable {T : Test f J} {u : Wire n C.size}

variable {H : Finset (Fin C.size)} {B : Type} {θ : (J → Bool) → B}

def vector (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size)) (x : J → Bool) :=
  fun g : ↥H => T.signal C g.val x

/-- The number of distinct joint Boolean vectors on the chosen gates.
No auxiliary symbols are counted here. -/
def diversity (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size)) :=
  (univ.image (vector T C H)).card

theorem compressed [Fintype B] {k A : ℕ}
    (hc : C.Computes interpretation (single f)) (hp : Clean T)
    (ha : T.Far C S r) (hs : n ≤ 44*S.card) (hg : C.size ≤ A*n)
    (hr : radius k A ≤ r) (hd : ∀ g ∈ H, Reads θ (T.signal C g))
    (he : Price θ h) (hh : bits k A*(5*h) ≤ n) :
    k*(n*volume J) ≤ charge T C H := by
  obtain ⟨F,⟨hF⟩,hp'⟩ := compress θ he
  have hk : Known T C H (extra θ F) := fun x y e g h => hp' _ (hd _ h) _ _ e
  have hv : Fintype.card (Site C) ≤ (1+3*A)*n := by
    rw [add_mul,one_mul,mul_assoc]
    exact (site_bound C).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _)
  have hr' : reach (600*(k+1)) (5*(1+3*A)) ≤ r := hr
  have hu := priced_amplify (G:=venue C) (ν:=owner T C) (data:=T.records C) (f:=localCode T C H)
    (T.crossing C hc) (owner_clustered T C) ha ((raw_inj C).comp T.inj)
    hs (by omega) hv (by omega) hr' hk.decodes hF card_symbol (by decide) hh
  linarith only [hu,local_sum hp C H]

theorem joint {k A : ℕ}
    (hc : C.Computes interpretation (single f)) (hp : Clean T)
    (ha : T.Far C S r) (hs : n ≤ 44*S.card) (hg : C.size ≤ A*n)
    (hr : radius k A ≤ r) (hd : diversity T C H ≤ 2^h) (hh : bits k A*(5*h) ≤ n) :
    k*(n*volume J) ≤ charge T C H := by
  let V := univ.image (vector T C H)
  let z (x : J → Bool) : ↥V := ⟨vector T C H x,mem_image_of_mem _ (mem_univ _)⟩
  have hr' (g) (e : g ∈ H) : Reads z (T.signal C g) := by
    intro x y he
    exact congrFun (congrArg Subtype.val he) ⟨g,e⟩
  have he : Fintype.card ↥V ≤ 2^h := by rw [Fintype.card_coe]; exact hd
  exact compressed hc hp ha hs hg hr hr' (Price.finite z he) hh

lemma budget (k A n : ℕ) : bits k A*(5*(n/(5*bits k A))) ≤ n := by
  rw [mul_left_comm,← mul_assoc]
  exact Nat.mul_div_le _ _


end QGCT.Quantum.Nonlinear
