module

public import QGCT.Cycles.CertificateBits

/-!
# Local Boolean circuit bounds for binary matrix identities
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

namespace Certificate

open Masking
variable {r b : ℕ} {J K : Type*}

def Budget (φ : BitString n → Prop) (d : ℕ) :=
  Synthesis interpretation (inputs n) {fun x => decide (φ x)} d

variable {φ ψ : BitString n → Prop} {u v : BooleanFunction n} {d e : ℕ}

theorem budget_iff (h : ∀ x, φ x ↔ u x=true)
    (hu : Synthesis interpretation (inputs n) {u} d) : Budget φ d := by
  have he : (fun x => decide (φ x))=u := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact decide_eq_true_iff.trans (h x)
  rwa [Budget,he]

theorem Budget.const (P : Prop) : Budget (n:=n) (fun _ => P) 1 :=
  Synthesis.const (decide P)

theorem Budget.and (a : Budget φ d) (b : Budget ψ e) :
    Budget (fun x => φ x ∧ ψ x) (d+e+1) :=
  budget_iff (fun _ => by simp) (Synthesis.and a b)

theorem Budget.or (a : Budget φ d) (b : Budget ψ e) :
    Budget (fun x => φ x ∨ ψ x) (d+e+1) :=
  budget_iff (fun _ => by simp) (Synthesis.or a b)

theorem budget_all {ι : Type*} [Fintype ι] (φ : ι → BitString n → Prop)
    (h : ∀ i, Budget (φ i) d) :
    Budget (fun x => ∀ i, φ i x) (Fintype.card ι*(d+1)+1) := by
  have hh := Synthesis.forall_mem (s:=inputs n) univ
    (fun i x => decide (φ i x)) (fun _ => d) (fun i _ => h i)
  simp only [sum_const,smul_eq_mul,card_univ] at hh
  apply budget_iff _ hh
  simp

def Scalar (f : BitString n → ZMod 2) (d : ℕ) :=
  Synthesis interpretation (inputs n) {fun x => bit.symm (f x)} d

variable {f g : BitString n → ZMod 2}

theorem Scalar.const (c : ZMod 2) : Scalar (n:=n) (fun _ => c) 1 :=
  Synthesis.const _

theorem Scalar.eq (a : Scalar f d) (b : Scalar g e) :
    Budget (fun x => f x=g x) (d+e+5) := by
  apply budget_iff _ (Synthesis.xor a b).not
  intro x
  have he (s t : Bool) : (!(s ^^ t))=true ↔ s=t := by cases s <;> cases t <;> decide
  exact ((he _ _).trans bit.symm.injective.eq_iff).symm

theorem Scalar.zero (a : Scalar f d) : Budget (fun x => f x=0) (d+1) := by
  apply budget_iff _ (Synthesis.not a)
  intro x
  rw [Bool.not_eq_true',← bit_zero,bit.symm.injective.eq_iff]

theorem Scalar.add (a : Scalar f d) (b : Scalar g e) :
    Scalar (fun x => f x+g x) (d+e+4) := by
  simp only [Scalar,bit_add]
  exact Synthesis.xor a b

theorem read_scalar {p q : ℕ} (name : Fin p → Fin q → Token r b)
    (i : Fin p) (j : Fin q) :
    Scalar (fun z => read (back n _ z) name i j) 0 := by
  simp only [Scalar,read,of_apply,Equiv.symm_apply_apply]
  exact Synthesis.of_mem ⟨Fin.natAdd n (addr (name i j)),rfl⟩

theorem product_scalar {p q t : ℕ} (name : Fin p → Fin t → Token r b)
    (name' : Fin t → Fin q → Token r b) (i : Fin p) (j : Fin q) :
    Scalar (fun z => (read (back n _ z) name * read (back n _ z) name') i j) (t*5+1) := by
  let F (k : Fin t) (z : BitString (n+width r b)) :=
    read (back n _ z) name i k * read (back n _ z) name' k j
  have hf (k : Fin t) :
      Synthesis interpretation (inputs (n+width r b)) {fun z => bit.symm (F k z)} 1 := by
    simp only [F,bit_mul]
    exact Synthesis.and (read_scalar name i k) (read_scalar name' k j)
  simpa only [card_univ,Fintype.card_fin,Scalar,Matrix.mul_apply,F] using
    synthesis_bit_sum univ F hf


theorem project_imp (a : Fin n) (P : Prop) :
    Budget (fun z => front n h z a=true → P) 1 := by
  by_cases hp : P
  · simp only [hp,implies_true]
    exact Budget.const _
  have hi : Synthesis interpretation (inputs (n+h)) {fun z => front n h z a} 0 :=
    Synthesis.of_mem ⟨a.castAdd h,rfl⟩
  exact budget_iff (fun _ => by simp [hp]) hi.not

theorem label_iff (P : BinaryPool (Fin n) (Fin r) J) (x : BitString n)
    (i j : Fin r) : P.source (visible x) j=P.target (visible x) i ↔
      P.F j=P.G i ∧ ∀ a, x a=true → P.left a j=P.right a i := by
  rw [BinaryPool.source,BinaryPool.target,Prod.mk.injEq,funext_iff]
  apply and_congr_right'
  apply forall_congr'
  intro a
  by_cases ha : x a=true <;> simp [visible,ha]

theorem label_budget (P : BinaryPool (Fin n) (Fin r) J) (i j : Fin r) :
    Budget (fun z => P.source (visible (front n h z)) j=P.target (visible (front n h z)) i)
      (n*2+3) := by
  simp only [label_iff]
  have ha := budget_all (fun a z => front n h z a=true → P.left a j=P.right a i)
    (fun a => project_imp a _)
  rw [Fintype.card_fin] at ha
  convert (Budget.const _).and ha using 1
  omega

end Certificate

end Quantified

end Switching

end QGCT.Cycles
