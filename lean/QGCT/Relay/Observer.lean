module

public import QGCT.Relay.Cloud

/-!
# A public bit with unrestricted nonuniform coherent access to the SAT witness oracle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

open Sight
variable {f : Word → Bool} {r d : ℕ} {Z : Type} [Fintype Z]

/-- Only the length and classical label can select the apparatus.
The effect reports rejection, including on malformed inputs. -/
def Accurate (f : Word → Bool) (b : Bool) (D : Process (BitString n) Z) :=
  ∀ x : Word, x.length = n → f x = b →
    (x ∈ sat.language → result D (row n x) ≤ 1/3) ∧
    (x ∉ sat.language → 2/3 ≤ result D (row n x))

def Assisted (f : Word → Bool) (d : ℕ) :=
  ∀ (n : ℕ) (b : Bool), ∃ (Z : Type) (_ : Fintype Z) (D : Process (BitString n) Z),
    D.steps ≤ (n+1)^d ∧ Accurate f b D

theorem Cloud.energy (C : Cloud f n r) (D : Process (BitString n) Z)
    (ha : Accurate f (f C.base) D) : r ≤ 36*D.steps^2 := by
  simpa only [Fintype.card_fin] using obstruction D (row n C.base)
    (fun i => row n (C.sample i)) C.off C.orthogonal
    ((ha _ C.base_length rfl).2 C.dark)
    (fun i => (ha _ (C.sample_length i) (C.same i)).1 (C.light i))

theorem Cloud.bound (C : Cloud f n r) (ha : Assisted f d) :
    r ≤ 36*(n+1)^(d*2) := by
  obtain ⟨Z,inst,D,ht,hs⟩ := ha n (f C.base)
  rw [pow_mul]
  exact (C.energy D hs).trans (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left ht 2))

theorem no_assistance (h : YonedaAI.UniformGoal)
    (hf : ComputableInPolyTime f encBits encBool) (d : ℕ) : ¬ Assisted f d := by
  intro ha
  obtain ⟨n,_,r,hr,⟨C⟩⟩ := clouds h hf 36 (d*2) 0
  exact hr.not_ge (C.bound ha)
end QGCT.Relay
