module

public import QGCT.Quantum.NonlinearLocal

/-!
# Charging each surviving gate only once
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

def charge (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size)) :=
  ∑ g ∈ genuine T C \ H, weight (T.signal C g)

lemma local_gates (T : Test f J) (C : Circuit signature n 1) (H : Finset (Fin C.size)) :
    ∑ g, influence (localCode T C H) (.gate g) ≤ 4*charge T C H := by
  unfold charge
  rw [mul_sum,← sum_subset (subset_univ (genuine T C \ H))
    (f:=fun g => influence (localCode T C H) (.gate g)) (fun _ _ e => no_charge e)]
  exact sum_le_sum fun g _ => local_le _ _ _ (.gate g)

lemma local_raw (hp : Clean T) (C : Circuit signature n 1) (H : Finset (Fin C.size)) :
    ∑ i, influence (localCode T C H) (.input i) ≤ n*(4*volume J) := by
  have h (i : Fin n) : influence (localCode T C H) (.input i) ≤ 4*volume J :=
    (local_le _ _ _ _).trans (Nat.mul_le_mul_left _ (hp.raw_load i))
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs

lemma local_sum (hp : Clean T) (C : Circuit signature n 1) (H : Finset (Fin C.size)) :
    ∑ w, influence (localCode T C H) w ≤ 4*(n*volume J + charge T C H) := by
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type,mul_add,mul_left_comm]
  exact Nat.add_le_add (local_raw hp C H) (local_gates T C H)

lemma card_symbol : Fintype.card Symbol ≤ 2^5 := by
  simp [Symbol]

private lemma arithmetic {k n U E B : ℕ}
    (h₁ : 600*(k+1)*(n*U) ≤ 150*B) (h₂ : B ≤ 4*(n*U+E)) : k*(n*U) ≤ E := by
  linarith only [h₁,h₂]

theorem load [Fintype B] {k A : ℕ}
    (hc : C.Computes interpretation (single f)) (hp : Clean T)
    (ha : T.Far C S r) (hs : n ≤ 44*S.card) (hg : C.size ≤ A*n)
    (hr : reach (600*(k+1)) (5*(1+3*A)) ≤ r)
    (hd : Known T C H θ) (he : Fintype.card B ≤ 2^h)
    (hh : tax (600*(k+1)) (5*(1+3*A))*h ≤ n) :
    k*(n*volume J) ≤ charge T C H := by
  have hv : Fintype.card (Site C) ≤ (1+3*A)*n := by
    rw [add_mul,one_mul,mul_assoc]
    exact (site_bound C).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _)
  have hu := amplify (G:=venue C) (ν:=owner T C) (data:=T.records C) (f:=localCode T C H)
    (T.crossing C hc) (owner_clustered T C) ha ((raw_inj C).comp T.inj)
    hs (by omega) hv (by omega) hr hd.decodes he card_symbol (by decide) hh
  exact arithmetic hu (local_sum hp C H)


end QGCT.Quantum.Nonlinear
