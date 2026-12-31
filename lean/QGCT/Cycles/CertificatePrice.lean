module

public import QGCT.Cycles.CertificateChecks

/-!
# Polynomial universal witness cost for binary rank predicates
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

variable {P : BinaryPool (Fin n) (Fin r) J} {M : Set (Fin n) → Prop}

theorem test_budget (P : BinaryPool (Fin n) (Fin r) J) (b : ℕ) (ij : Fin r × Fin r) :
    Budget (fun z => Test P (front n _ z)
      (read (back n _ z) (nameA b)) (read (back n _ z) (nameB b))
      (read (back n _ z) nameU) (read (back n _ z) nameV) ij)
      (5*r+5*b+2*n+25) := by
  let c := (1 : Rect (ZMod 2) r r) ij.1 ij.2
  have ha := read_scalar (n:=n) (nameA b) ij.1 ij.2
  have h₁ := (product_scalar (n:=n) (nameA b) (nameB b) ij.1 ij.2).eq (Scalar.const c)
  have h₂ := ((product_scalar (n:=n) (b:=b) nameU nameV ij.1 ij.2).add (Scalar.const c)).eq ha
  have h₃ := ha.zero.or (label_budget P ij.1 ij.2)
  convert h₁.and (h₂.and h₃) using 1 <;> first | rfl | omega

def verificationCost (n r b : ℕ) := r*r*(5*r+5*b+2*n+26)+2

theorem verify_cost (P : BinaryPool (Fin n) (Fin r) J) (b : ℕ) :
    Moments.size (verify P b) ≤ verificationCost n r b := by
  have h : Budget (fun z => good P b (front n _ z) (back n _ z))
      (Fintype.card (Fin r × Fin r)*(5*r+5*b+2*n+25+1)+1) :=
    budget_all _ (test_budget P b)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  exact (Synthesis.not h).complexity_le

theorem universal_cost (hp : Realizes (ZMod 2) P b M) :
    witnessCost (width r b) (2^width r b) (predicate M) ≤ verificationCost n r b :=
  (witnessCost_le (decision_eq hp)).trans (verify_cost P b)

def embed (n h : ℕ) (x : BitString (n+h)) :=
  Fin.append (dual (front n h x)) (back n h x)

theorem embed_size (n h : ℕ) : complexity interpretation (embed n h) ≤ n := by
  have h₀ : complexity interpretation (front n h)=0 :=
    complexity_wiring (Fin.castAdd h)
  have h₁ : complexity interpretation (back n h)=0 :=
    complexity_wiring (Fin.natAdd n)
  have h₂ := complexity_comp_le (I:=interpretation) (front n h) dual
  rw [h₀,zero_add] at h₂
  apply (complexity_append_le (dual ∘ front n h) (back n h)).trans
  rw [h₁,add_zero]
  exact h₂.trans (dual_size _)

theorem witness_restrict (h : ℕ) (f : BooleanFunction (n+n)) :
    witnessCost h (2^h) (f ∘ dual (n:=n)) ≤ n+witnessCost h (2^h) f := by
  obtain ⟨v,hv,hs⟩ := witnessCost_spec (b:=h) (t:=2^h)
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))) le_rfl f
  have he : decision n h (2^h) (v ∘ embed n h)=f ∘ dual := by
    rw [← hv]
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,decision_iff,embed,front_append,back_append]
  apply (witnessCost_le he).trans
  rw [← hs]
  exact (complexity_comp_le (I:=interpretation) (embed n h) (single v)).trans
    (Nat.add_le_add_right (embed_size _ _) _)

theorem restricted_cost {P : BinaryPool (Fin (n+n)) (Fin r) J}
    {M : Set (Fin (n+n)) → Prop} (hp : Realizes (ZMod 2) P b M) :
    witnessCost (width r b) (2^width r b) (predicate M ∘ dual (n:=n)) ≤
      n+verificationCost (n+n) r b :=
  (witness_restrict _ _).trans (Nat.add_le_add_left (universal_cost hp) _)

end Certificate

end Quantified

end Switching

end QGCT.Cycles
