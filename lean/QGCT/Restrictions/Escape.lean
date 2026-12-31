module

public import QGCT.Restrictions.Literals

/-!
# A gate can first leave the literals only on two different axes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

variable {a : Sample n r k} {f g : BooleanFunction n}

def separated (a : Sample n r k) (f g : BooleanFunction n) :=
  ∃ u v : Signed r, u.1 ≠ v.1 ∧ fits a f (coord u) ∧ fits a g (coord v)

theorem closed_unary (hf : ordinary a f) (o : Bool → Bool) :
    ordinary a (fun y => o (f y)) := by
  obtain ⟨⟨u,c⟩,hu⟩ := hf
  exact ordinary_unary a _ u (fun p => o (p ^^ c)) (fun j => congrArg o (hu j))

theorem binary_change (hf : ordinary a f) (hg : ordinary a g) (o : Bool → Bool → Bool)
    (h : ¬ ordinary a (fun y => o (f y) (g y))) : separated a f g := by
  obtain ⟨⟨u,c⟩,hu⟩ := hf
  obtain ⟨⟨v,d⟩,hv⟩ := hg
  unfold fits agrees at hu hv
  cases u with
  | none =>
    apply False.elim (h _)
    refine ordinary_unary a _ v (fun p => o c (p ^^ d)) fun j => ?_
    rw [hu j,hv j]
    simp [literal,readAxis]
  | some i =>
    cases v with
    | none =>
      apply False.elim (h _)
      refine ordinary_unary a _ (some i) (fun p => o (p ^^ c) d) fun j => ?_
      rw [hu j,hv j]
      simp [literal,readAxis]
    | some j =>
      by_cases hij : i = j
      · subst j
        apply False.elim (h _)
        refine ordinary_unary a _ (some i) (fun p => o (p ^^ c) (p ^^ d)) fun l => ?_
        rw [hu l,hv l]
        rfl
      exact ⟨(i,c),(j,d),hij,hu,hv⟩

def Escaped (a : Sample n r k) (S : Pool n) := ∃ f ∈ S, ¬ ordinary a f

theorem initial (a : Sample n r k) : ¬ Escaped a (inputs n) := by
  rintro ⟨f,hf,h⟩
  exact h (ordinary_inputs a hf)

def fresh (a : Sample n r k) (S : Pool n) (f : BooleanFunction n) :=
  ¬ ordinary a f ∧ ¬ Escaped a S

theorem binary_escape (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (S : Pool n) (hv : ∀ j, v j ∈ S) :
    ∃ f g, ∀ a : Sample n r k, fresh a S (applyGate o v) → separated a f g := by
  have hh (a : Sample n r k) (ha : ¬ Escaped a S) (j) : ordinary a (v j) :=
    by_contra fun hn => ha ⟨_,hv j,hn⟩
  cases o with
  | const b => exact ⟨(fun _ => b),(fun _ => b),fun a h => (h.1 (ordinary_const a b)).elim⟩
  | not => exact ⟨v 0,v 0,fun a h => (h.1 (closed_unary (hh a h.2 0) (!·))).elim⟩
  | and => exact ⟨v 0,v 1,fun a h => binary_change (hh a h.2 0) (hh a h.2 1) (· && ·) h.1⟩
  | or => exact ⟨v 0,v 1,fun a h => binary_change (hh a h.2 0) (hh a h.2 1) (· || ·) h.1⟩

end QGCT.Restrictions
