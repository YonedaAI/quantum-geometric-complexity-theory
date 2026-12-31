module

public import QGCT.Gap.PeriodDrift
public import QGCT.Gap.SpectrumSuccinct

/-!
# An exact last gap from two consecutive generators

The elementary consecutive-coin case of the Frobenius
problem supplies examples with long initial transients.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

namespace Coins

variable {a C T d : ℕ} {f g : ℕ → ℝ}

def generators (a : ℕ) (i : Fin 2) := a + i.val

def conductor (a : ℕ) := a*(a-1)

theorem represent (ha : 2 ≤ a) (hn : conductor a ≤ N) :
    Bits.generated (generators a) N := by
  have hp : 0 < a := by omega
  have hr := Nat.mod_lt N hp
  have he := Nat.mod_add_div N a
  have hs : a-1 ≤ N / a := by
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hn)
  refine ⟨![N/a - N%a,N%a],?_⟩
  simp [Fin.sum_univ_succ,generators]
  rw [Nat.mul_sub,Nat.add_mul,one_mul]
  have := Nat.mul_le_mul_left a (show N%a ≤ N/a by omega)
  omega

theorem last_gap (ha : 2 ≤ a) :
    ¬ Bits.generated (generators a) (conductor a-1) := by
  rintro ⟨q,hq⟩
  simp [Fin.sum_univ_succ,generators,Nat.add_mul] at hq
  have hpos : 0 < conductor a := Nat.mul_pos (by omega) (by omega)
  have he : a*(q 0+q 1)+q 1 = conductor a-1 := by rw [Nat.mul_add]; omega
  have hl : q 0+q 1 < a-1 := by
    by_contra! hn
    have : conductor a ≤ a*(q 0+q 1) := Nat.mul_le_mul_left _ hn
    omega
  have hr : a*(q 0+q 1+1) ≤ conductor a := Nat.mul_le_mul_left _ hl
  rw [Nat.mul_succ] at hr
  omega

structure Last (f : ℕ → ℝ) (C : ℕ) : Prop where
  pos : 0 < C
  upper : ∀ N, C ≤ N → f N = 0
  gap : f (C-1) ≠ 0

theorem last_of_iff (ha : 2 ≤ a) (h : ∀ N, f N = 0 ↔ Bits.generated (generators a) N) :
    Last f (conductor a) :=
  ⟨Nat.mul_pos (by omega) (by omega),fun N hn => (h N).mpr (represent ha hn),
    fun he => last_gap ha ((h _).mp he)⟩

theorem Last.tail (h : Last f C) (hd : 0 < d) : Tail f T d ↔ C ≤ T := by
  have hp := h.pos
  constructor
  · intro ht
    by_contra! hn
    apply h.gap
    rw [← ht _ (by omega)]
    exact h.upper _ (by omega)
  exact fun ht N hn => (h.upper _ (by omega)).trans (h.upper _ (by omega)).symm

theorem Last.add (hf : Last f C) (hg : Last g T) (hu : ∀ N, 0 ≤ f N)
    (hv : ∀ N, 0 ≤ g N) : Last (fun N => f N + g N) (max C T) := by
  refine ⟨hf.pos.trans_le (le_max_left _ _),fun N hn => ?_,?_⟩
  · rw [hf.upper _ ((le_max_left _ _).trans hn),hg.upper _ ((le_max_right _ _).trans hn),
      add_zero]
  intro he
  rcases le_total C T with h|h
  · rw [max_eq_right h] at he
    exact hg.gap (by linarith [hu (T-1),hv (T-1)])
  rw [max_eq_left h] at he
  exact hf.gap (by linarith [hu (C-1),hv (C-1)])

end Coins

end QGCT.Gap.Cover.Determinants
