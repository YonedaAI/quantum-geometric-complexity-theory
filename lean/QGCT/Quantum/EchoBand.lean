module

public import QGCT.Quantum.EchoLimit

/-!
# Finding a sparse interval of multiplicities
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

def band [Fintype V] (a : V → ℕ) (D H : ℕ) :=
  univ.filter fun v => D < a v ∧ a v ≤ H

def hubs (L r : ℕ) := 200*L*Venue.palette 6 r

lemma hubs_mono (L : ℕ) : Monotone (hubs L) := by
  intro s t h
  have he := Nat.pow_le_pow_right (show 0 < 6 by decide) h
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul he he) _)

lemma sparse_step (P : ℕ → ℕ) (b L n : ℕ) (hp : ∀ i, P i ≤ L*n) :
    ∃ i ∈ range (b*L+1), b*P (i+1) ≤ b*P i + n := by
  by_contra! h
  have he (i : ℕ) (hi : i ≤ b*L) : (i+1)*n < b*P (i+1) := by
    induction i with
    | zero => simpa using lt_of_le_of_lt (Nat.le_add_left n _) (h 0 (by simp))
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := h (i+1) (mem_range.mpr (by omega))
      rw [Nat.succ_mul]
      exact lt_trans (Nat.add_lt_add_right h₁ n) h₂
  have hh := (he _ le_rfl).trans_le (Nat.mul_le_mul_left b (hp _))
  rw [Nat.succ_mul,mul_assoc] at hh
  omega

lemma sparse_band [Fintype V] (a : V → ℕ) (b : ℕ) (f : ℕ → ℕ)
    (hf : Monotone f) (hv : Fintype.card V ≤ L*n) :
    ∃ i ∈ range (b*L+1), b*(band a (f i) (f (i+1))).card ≤ n := by
  let X i := univ.filter fun v => a v ≤ f i
  obtain ⟨i,hi,h⟩ := sparse_step (fun j => (X j).card) b L n
    (fun _ => (card_le_univ _).trans hv)
  have hx : X i ⊆ X (i+1) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hv).2 (hf (Nat.le_succ i))⟩
  have he : band a (f i) (f (i+1)) = X (i+1) \ X i := by
    ext v
    simp [band,X,and_comm]
  refine ⟨i,hi,?_⟩
  rw [he,card_sdiff_of_subset hx,Nat.mul_sub]
  omega

end QGCT.Quantum.Echo
