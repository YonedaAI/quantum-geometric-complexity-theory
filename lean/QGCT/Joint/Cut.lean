module

public import QGCT.Joint.Arithmetic
public import QGCT.Holography.Encoding

/-!
# Exact capacity for recovering a class of odd-degree Frobenius measurements
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing

/-- The observer is required to recover only the operators of inputs in
its own label class. The place is fixed independently of the input. -/
def LocalRead (P : Place k) (V : E → Matrix A (Sector f n b) ℂ) : Prop :=
  ∀ x : BitString n, f (List.ofFn x) = b →
    Recovers V (atPlace k p P (phase f n b x))

theorem idle (x : BitString n) (hx : f (List.ofFn x) ≠ b) :
    Phase.matrix (phase f n b x) = 1 := by
  rw [Phase.matrix,←diagonal_one,diagonal_eq_diagonal_iff]
  intro i
  obtain ⟨w,rfl⟩ := onto f n b i
  simp [phase,sector,replies,hx]

theorem local_iff {P : Place k} (hP : Odd (degree P)) :
    LocalRead k p P V ↔ Labels V := by
  constructor
  · intro h
    apply Resolves.labels _ (separates f n b)
    intro x
    by_cases ht : f (List.ofFn x) = b
    · simpa only [odd k p hP] using h x ht
    rw [idle x ht]
    exact ⟨1,fun e => by simp⟩
  intro h x _
  rw [odd k p hP]
  exact h.resolves (phase f n b) x

def Fits (P : Place k) (f : Word → Bool) (n : ℕ) (b : Bool) (d : ℕ) :=
  ∃ (A E : Type) (_ : Fintype A) (_ : Fintype E) (V : E → Matrix A (Sector f n b) ℂ),
    Encodes V ∧ LocalRead k p P V ∧ Fintype.card A ≤ d

theorem fits_iff {P : Place k} (hP : Odd (degree P)) (d : ℕ) :
    Fits k p P f n b d ↔ width f n b ≤ d := by
  constructor
  · rintro ⟨A,E,ia,ie,V,he,hv,hd⟩
    exact (he.dimension ((local_iff k p hP).mp hv)).trans hd
  intro h
  exact ⟨Sector f n b,Unit,inferInstance,inferInstance,plain _,plain_encoding,
    fun _ _ => plain_recovers _,h⟩

theorem synthesis {P : Place k} (hP : Odd (degree P)) (S : Finset (BitString n)) :
    LocalRead k p P V ∧ Recovers V (probe (phase f n b) S) ↔
    ∀ M, Recovers V M := by
  rw [local_iff k p hP]
  constructor
  · rintro ⟨h,hs⟩
    exact h.full hs (probe_nonzero _ _)
  intro h
  exact ⟨fun _ => h _,h _⟩
end QGCT.Joint
