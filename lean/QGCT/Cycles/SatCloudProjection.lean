module

public import QGCT.Cycles.SatCloudApprox

/-!
# Counting successful restrictions by projection

A short variable either has a first witness coordinate or does not
occur. Save its displaced bit in the first case and the chosen sign
in the second. Coordinates used to certify the remaining clauses
can depend on the chosen assignment.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

variable {x : Word} {A : Fin t → Option (Fin n)}

def Projected (x : Word) (A : Fin t → Option (Fin n)) (k : ℕ) (z : BitString t) :=
  ∃ w : BitString n, ∃ idx : Fin k → Fin n,
    (∀ i j, A i = some j → w j = z i) ∧
    ∀ v : BitString n, (∀ i j, A i = some j → v j = w j) →
      (∀ l, v (idx l) = w (idx l)) → Relay.row n x v = true

theorem projection_bound (S : Finset (BitString t))
    (h : ∀ z ∈ S, Projected x A k z) :
    S.card * 2^n ≤ Fintype.card (Accepted x n) * (2^t * 2^k) := by
  choose w idx ha hold using (fun z : S => h _ z.property)
  let patch (z : S) (v : BitString n) : BitString n :=
    fun j => if some j ∈ Set.range A ∨ j ∈ Set.range (idx z) then w z j else v j
  have first_fix (z : S) (v : BitString n) (i j) (he : A i = some j) :
      patch z v j = w z j := ite_eq_left (Or.inl ⟨i,he⟩)
  have last_fix (z : S) (v : BitString n) (l) :
      patch z v (idx z l) = w z (idx z l) := ite_eq_left (Or.inr ⟨l,rfl⟩)
  have ok (z : S) (v : BitString n) : Relay.row n x (patch z v) = true :=
    hold z _ (first_fix z v) (last_fix z v)
  let saved (z : S) (v : BitString n) : BitString t :=
    fun i => (A i).elim (z.val i) v
  let encode : S × BitString n → Accepted x n × (BitString t × BitString k) :=
    fun p => (⟨patch p.1 p.2,ok p.1 p.2⟩,saved p.1 p.2,p.2 ∘ idx p.1)
  have hi : Function.Injective encode := by
    rintro ⟨z,v⟩ ⟨u,y⟩ e
    have ep : patch z v = patch u y := congrArg (fun p => p.1.val) e
    have es : saved z v = saved u y := congrArg (fun p => p.2.1) e
    have ez : z = u := by
      apply Subtype.ext
      funext i
      cases he : A i with
      | none => simpa only [saved,he,Option.elim_none] using congrFun es i
      | some j =>
        have hw := congrFun ep j
        rwa [first_fix z v i j he,first_fix u y i j he,ha z i j he,ha u i j he] at hw
    subst u
    congr 1
    funext j
    by_cases hj : some j ∈ Set.range A
    · obtain ⟨i,he⟩ := hj
      simpa only [saved,he,Option.elim_some] using congrFun es i
    by_cases hl : j ∈ Set.range (idx z)
    · obtain ⟨l,rfl⟩ := hl
      exact congrFun (congrArg (fun p => p.2.2) e) l
    simpa only [patch,ite_eq_right (not_or.mpr ⟨hj,hl⟩)] using congrFun ep j
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,BitString,
    Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective encode hi

theorem thin_projection {M : ℕ → ℕ} (hx : x.length = n) (ht : thin M x = true)
    (S : Finset (BitString t)) (h : ∀ z ∈ S, Projected x A k z) :
    M n * S.card < 2^t * 2^k := by
  have he := ((thin_iff M hx).mp ht).2
  have hh := Nat.mul_le_mul_left (M n) (projection_bound S h)
  apply Nat.lt_of_mul_lt_mul_right (a := 2^n)
  nlinarith only [hh,Nat.mul_lt_mul_of_pos_right he (by positivity : 0 < 2^t*2^k)]

end Suffix

end CloudGeometry

end QGCT.Cycles
