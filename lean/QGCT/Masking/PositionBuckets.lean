module

public import QGCT.Masking.PositionProfile

/-!
# Covering tuples by unions of prefix classes

On n bits, every tuple of length d fits in the union of d classes
of fixed h-bit prefixes. The number of possible unions is at most
2^(h*d), and each contains at most d*2^(n-h) positions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {n h p d : ℕ}

def bucket (p : ℕ) (z : Fin d → BitString h) : Pool (h+p) :=
  univ.image fun i : Fin d × BitString p => Fin.append (z i.1) i.2

theorem bucket_width (p : ℕ) (z : Fin d → BitString h) :
    (bucket p z).card ≤ d * 2^p := by
  refine card_image_le.trans ?_
  simp [BitString]

theorem bucket_contains (xs : Fin d → BitString (h+p)) (i : Fin d) :
    xs i ∈ bucket p (front h p ∘ xs) :=
  mem_image.mpr ⟨(i,back h p (xs i)),mem_univ _,append_front_back (xs i)⟩

theorem universal_buckets (hh : h ≤ n) (d : ℕ) :
    ∃ F : Family n, F.card ≤ 2^(h*d) ∧
      (∀ D ∈ F, D.card ≤ d*2^(n-h)) ∧
      ∀ xs : Fin d → BitString n, ∃ D ∈ F, ∀ i, xs i ∈ D := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨univ.image (bucket (d := d) (h := h) p),card_image_le.trans ?_,?_,?_⟩
  · simp [BitString,pow_mul]
  · intro D hd
    obtain ⟨z,_,rfl⟩ := mem_image.mp hd
    simpa using bucket_width p z
  exact fun xs => ⟨_,mem_image_of_mem _ (mem_univ (front h p ∘ xs)),bucket_contains xs⟩

end Positions

end QGCT.Masking
