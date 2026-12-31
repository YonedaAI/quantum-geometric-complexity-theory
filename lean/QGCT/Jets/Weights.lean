module

public import QGCT.Jets.Finite
public import QGCT.Spectral.State

/-!
# Spectral law of the fixed state

Weights are sums over entire fibers of the level map. Positivity
detects exactly the same levels as the finite leading determinants.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison

def atIndex (s : Bool) (i j : ℕ) := level s i (word j)

def share (s : Bool) (i k : ℕ) :=
  ∑' j : (atIndex s i) ⁻¹' ({k} : Set ℕ), mass j

theorem share_sum (s : Bool) (i : ℕ) : HasSum (share s i) 1 :=
  normalized.tsum_fiberwise (atIndex s i)

theorem law (s : Bool) (i : ℕ) : Law (share s i) frequency :=
  ⟨⟨ordered,freq_nonneg,freq_lt,freq_limit⟩,fun _ => tsum_nonneg (fun _ => (mass_pos _).le),
    (share_sum s i).summable,(share_sum s i).tsum_eq.le⟩

variable {s : Bool} {i k : ℕ} {A : Set Word}

theorem share_pos : 0 < share s i k ↔ k ∈ band s i := by
  constructor
  · intro hp
    by_contra hn
    have : IsEmpty ((atIndex s i) ⁻¹' ({k} : Set ℕ)) :=
      ⟨fun j => hn ⟨word j,j.property⟩⟩
    exact hp.ne' tsum_empty
  rintro ⟨w,hw⟩
  have h : atIndex s i (index w) = k := by rw [atIndex,word_index,hw]
  exact (normalized.summable.subtype (fun j => atIndex s i j = k)).tsum_pos
    (fun _ => (mass_pos _).le) ⟨index w,h⟩ (mass_pos _)

theorem Decides.share_bound (hi : Decides i A) (he : Easy s A) :
    ∃ K, ∀ k, share s i k ≠ 0 → k ≤ K := by
  obtain ⟨K,hK⟩ := hi.bound he
  refine ⟨K,fun k hk => ?_⟩
  obtain ⟨w,rfl⟩ := share_pos.mp (lt_of_le_of_ne ((law s i).nonnegative k) hk.symm)
  exact hK w

def transform (s : Bool) (i : ℕ) := signal (share s i) frequency

theorem at_origin (s : Bool) (i n : ℕ) :
    iteratedDeriv n (transform s i) 0 = correlation s i n := by
  rw [transform,(law s i).derivatives,correlation,measured,Complex.ofReal_re]
  have hh := ((data s i).has n).tsum_fiberwise (atIndex s i)
  unfold jet
  exact (hh.congr_fun fun k => by
    simp only [Jets.term,Jets.coeff,mul_zero,Real.exp_zero,mul_one,share,← tsum_mul_right]
    apply tsum_congr
    intro j
    have he : atIndex s i j = k := j.property
    change mass j * frequency k ^ n = mass j * frequency (atIndex s i j) ^ n
    rw [he]).tsum_eq

end QGCT.Comparison
