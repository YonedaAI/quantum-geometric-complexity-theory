module

public import QGCT.Gap.TourPivot

/-!
# Charging the last unassigned submatrix

The private-successor witness works for every pair of
distinct remaining vertices, even within one block.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {d : Bool} {x : BitString (m*m)} {e : Fin (m*m)}

variable {r : ℕ}

def tail (H : Finset (Fin m)) := ((univ \ H).offDiag).image finProdFinEquiv

theorem tail_card (H : Finset (Fin m)) :
    (tail H).card = (univ \ H).card * ((univ \ H).card - 1) := by
  rw [tail,card_image_of_injective _ finProdFinEquiv.injective,offDiag_card,Nat.mul_sub_one]

theorem tail_uses (hs : Space C H) (hc : Clear C H M) (he : e ∈ tail H) :
    Uses (test M) e := by
  obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp he
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp hh
  have hu' : u ∉ H := (mem_sdiff.mp hu).2
  have hv' : v ∉ H := (mem_sdiff.mp hv).2
  change Uses (test M) (slot false u v)
  exact (hc.good hu').essential (d := false) hs (hc.mono (subset_insert u H)) hu' hv' hne
    (hc.free hu' hv' false)

theorem fresh_total (C : Fin m → Fin k) (H : Finset (Fin m))
    (hf : ∀ g, r ≤ (fresh C H g).card) : k*r ≤ (univ \ H).card := by
  have hh := sum_le_sum (s := (univ : Finset (Fin k))) (fun g _ => hf g)
  simpa [fresh,part,sum_card_fiberwise_eq_card_filter] using hh

theorem tail_score (hs : Space C H) (hc : Clear C H M) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hf : ∀ g, r ≤ (fresh C H g).card) :
    Score (test M) ((k:ℝ)*(k-1)*r^2-1) := by
  have h₁ := fresh_total C H hf
  have h₂ : (k-1)*r ≤ (univ \ H).card - 1 := by
    rw [Nat.sub_one_mul]
    omega
  have h₃ : k*(k-1)*r^2 ≤ (tail H).card := by
    rw [tail_card,show k*(k-1)*r^2 = k*r*((k-1)*r) by ring]
    exact Nat.mul_le_mul h₁ h₂
  have he := fun e he => tail_uses hs hc (e := e) he
  refine ⟨(Credit.support (tail H) he).mono ?_,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr h₃
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_pow] at hh
    exact sub_le_sub_right hh _
  have hp : 0 < k-1 := by omega
  obtain ⟨e,he'⟩ := card_pos.mp ((by positivity : 0 < k*(k-1)*r^2).trans_le h₃)
  exact surjective_of_uses (he e he')

end QGCT.Gap.Slices.Cut.Tour
