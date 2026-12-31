module

public import QGCT.Masking.QueryFusionPacket

/-!
# Size of a pairwise compatible family in terms of the largest usable even order

The logarithm of the number of choices controls 2^(n/(1+k)) up to a
fixed power, where k is the capped half-order of the available data.
All members factor through a common quotient.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Mixed (amplitude hidden)
open Magnitude (extent)

variable {t p l : ℕ} {S : Set ℕ}

def load (U : ℕ → Set ℕ) (n : ℕ) := 2^(n/(Magnitude.depth U n+1))

def Mass (α : ℝ) (M : Magnitude.Tests) (L : ℕ → ℕ) :=
  ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop,
    ∃ (A : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ A ∧
      size g ≤ B n ∧ (∀ r, Tree (width α n) r g) ∧ 2^(L n) ≤ A.ncard ∧
      ∀ f ∈ A, ∀ v ∈ A, M n f v

def room (α : ℝ) (U : ℕ → Set ℕ) (p n : ℕ) :=
  2^hidden (width α n) (extent (U n) (width α n)) p - 1

theorem Lower.mass (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1) :
    ∃ p : ℕ, 0 < p ∧ Mass α M (room α U p) := by
  obtain ⟨a,ha',D,hd,hD⟩ := h
  obtain ⟨p,hp,hu⟩ := envelope ha hl hd ha'
  have hm := (linear_width hl).poly
  refine ⟨p,hp,fun n => width α n*(6*(n+1)) + Mixed.budget (width α n) (D n),?_,?_⟩
  · unfold Mixed.budget Oscillation.cost evalCost stepCost easyBudget
    fun_prop
  filter_upwards [hD,hu] with n hn hh
  obtain ⟨P⟩ := chart_of_le (within hl n)
  obtain ⟨A,g,hg,hc,hs,he⟩ := packet hp (width α n) (D n) (U n)
  let J := fun v : BooleanFunction (width α n) => v ∘ P.drop
  refine ⟨J '' A,J g,Set.mem_image_of_mem J hg,(gate.comp _ P.down g).trans
    (Nat.add_le_add_left hc _),Tree.fixed (P := P) (fun _ _ he => congrArg g he),?_,?_⟩
  · rw [Set.ncard_image_of_injective _ (show Function.Injective J from P.inj)]
    exact hs
  rintro _ ⟨f,hf,rfl⟩ _ ⟨v,hv,rfl⟩
  obtain ⟨hu,hv⟩ := he f hf v hv
  exact hn P f v hu (Joint.band_mono hv le_rfl (hh _ (Mixed.fits ..)))

theorem room_bound (ha : 0 < α) (hp : 0 < p) (U : ℕ → Set ℕ) :
    ∃ c : ℕ, ∀ᶠ n in atTop, load U n ≤ (room α U p n+2)^c := by
  obtain ⟨A,hA,hW⟩ := wide ha
  refine ⟨(p+p+(p+p)+(2+1))*A,?_⟩
  filter_upwards [hW] with n hn
  apply (extent_bound (W := U n) hA hn).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.mul_le_mul_right 2 (Mixed.hidden_le hp _ _)).trans
  let z := room α U p n+2
  have hz : 2 ≤ z := by unfold z; omega
  have hh : 2^hidden (width α n) (extent (U n) (width α n)) p ≤ z := by
    unfold z room
    omega
  have he : z^(p+p+(p+p)+(2+1)) = (z^p * z^p)^2 * z^2 * z := by ring
  rw [he]
  have ht : 4 ≤ z^2 := Nat.pow_le_pow_left hz 2
  gcongr

theorem Lower.packing (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1) :
    ∃ L, Mass α M L ∧ ∃ c : ℕ, ∀ᶠ n in atTop, load U n ≤ (L n+2)^c := by
  obtain ⟨p,hp,hm⟩ := h.mass ha hl
  exact ⟨_,hm,room_bound ha hp U⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
