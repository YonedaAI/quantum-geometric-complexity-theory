module

public import QGCT.Cycles.SatCloudOverlap

/-!
# A finite minimax law for approximate copies

Write ℓ for the binary length of the requested depth m, and r for
that of the cloud cap. The necessary cost is at least
8(r−1)(ℓ−size(ℓ)−6)−11. The sufficient cost is r(8ℓ+8s+19)+24
where s can be fixed for polynomial caps and fixed accuracy.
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

def cutoff (m : ℕ) := m.size - (m.size.size + 7)

theorem cutoff_fit (hm : m.size.size+7 ≤ m.size) : nameBudget (cutoff m) ≤ m := by
  have he : cutoff m + m.size.size + 6 < m.size := by unfold cutoff;omega
  have hu : m.size < 2^m.size.size := Nat.size_le.mp le_rfl
  have hk : cutoff m ≤ m.size := Nat.sub_le ..
  have ha : 8*cutoff m+11+23 ≤ 64*2^m.size.size := by omega
  calc
    _ ≤ (8*cutoff m+11+23) * 2^cutoff m := by
      unfold nameBudget
      rw [add_mul (8*cutoff m+11)]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ ≤ 64*2^m.size.size * 2^cutoff m := Nat.mul_le_mul_right _ ha
    _ = 2^(cutoff m+m.size.size+6) := by rw [pow_add,pow_add];ring
    _ ≤ m := Nat.lt_size.mp he

def noisyForces (m M t L : ℕ) :=
  ∀ f : Word → Bool, Cap f (m+L) M → Approx f (m+L) m t

theorem noise_required {M L : ℕ} (h : noisyForces m M t L) (ht : 3 ≤ t)
    (hm : m.size.size+7 ≤ m.size) :
    (M.size-1) * (8*(m.size-(m.size.size+6))) ≤ L+11 := by
  have he := h _ (thin_cap (fun _ => M) _)
  have hu := noisy_lower he ht (cutoff_fit hm)
  rw [scale,show cutoff m+1 = m.size-(m.size.size+6) by unfold cutoff;omega] at hu
  simpa using hu

theorem noisy_minimax {C M s : ℕ} (ht : 3 ≤ t) (hr : M.size ≤ C*m.size)
    (hs : C*(t+1) ≤ 2^s) (hm : 8*(m.size+s)+19 ≤ m)
    (ha : m.size.size+7 ≤ m.size) :
    ∃ L, noisyForces m M t L ∧ (∀ K, noisyForces m M t K → L ≤ K) ∧
      (M.size-1)*(8*(m.size-(m.size.size+6))) ≤ L+11 ∧
      L ≤ border (m.size+s) M.size := by
  have he : noisyForces m M t (border (m.size+s) M.size) :=
    fun _ h => h.near_full hr hs hm le_rfl
  have hh : ∃ L, noisyForces m M t L := ⟨_,he⟩
  exact ⟨Nat.find hh,Nat.find_spec hh,fun _ h => Nat.find_min' hh h,
    noise_required (Nat.find_spec hh) ht ha,Nat.find_min' hh he⟩

theorem noise_ratio_lower {c L u v : ℕ} (hr : 4*(c+1) ≤ r)
    (hu : 4*(c+1)*v ≤ u) (hv : 1 ≤ v)
    (h : (r-1)*(8*(u-v)) ≤ L+11) : c*(8*r*u) ≤ (c+1)*L := by
  have ht : v ≤ u := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(c+1))).trans hu
  have he : 8*r*u ≤ L + 11 + 8*u + 8*r*v := by
    have hi : r-1+1 = r := by omega
    have hj := Nat.sub_add_cancel ht
    nlinarith only [h,congrArg (fun z => z*(8*(u-v))) hi,congrArg (fun z => r*(8*z)) hj,
      Nat.sub_le u v]
  have hk := Nat.le_mul_of_pos_right r (hv.trans ht)
  nlinarith only [Nat.mul_le_mul_left (c+1) he,Nat.mul_le_mul_right u hr,
    Nat.mul_le_mul_left r hu,hk,hr]

theorem noise_ratio_upper {c s u : ℕ} (hr : 1 ≤ r) (hu : c*(s+6) ≤ u) :
    c*border (u+s) r ≤ (c+1)*(8*r*u) := by
  unfold border
  nlinarith only [Nat.mul_le_mul_left r hu,Nat.mul_le_mul_left c hr,Nat.zero_le c]

theorem sharp_noise {C M s c : ℕ} (ht : 3 ≤ t) (hr : M.size ≤ C*m.size)
    (hs : C*(t+1) ≤ 2^s) (hm : 8*(m.size+s)+19 ≤ m)
    (hr' : 4*(c+1) ≤ M.size)
    (hv : 4*(c+1)*(m.size.size+6) ≤ m.size) (hu : c*(s+6) ≤ m.size) :
    ∃ L, noisyForces m M t L ∧ (∀ K, noisyForces m M t K → L ≤ K) ∧
      c*(8*M.size*m.size) ≤ (c+1)*L ∧ c*L ≤ (c+1)*(8*M.size*m.size) := by
  have ha : m.size.size+7 ≤ m.size := by
    nlinarith only [hv,Nat.zero_le c,Nat.zero_le m.size.size]
  obtain ⟨L,hL,hk,hl,hh⟩ := noisy_minimax ht hr hs hm ha
  exact ⟨L,hL,hk,noise_ratio_lower hr' hv (by omega) hl,
    (Nat.mul_le_mul_left _ hh).trans (noise_ratio_upper (by omega) hu)⟩

end Suffix

end CloudGeometry

end QGCT.Cycles
