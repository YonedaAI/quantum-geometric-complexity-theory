module

public import QGCT.Masking.QueryVectorMajority

/-!
# Three-site transport survives an arbitrary number of disjoint switches
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable (J : Encoder n j)

theorem Encoder.extend_adjusts (h : J.Adjusts 3) (p : ℕ) : (J.extend p).Adjusts 3 := by
  intro d hd xs U D hD
  let F (u : BitString p) (i : Fin d) := hit (shift u (tag (xs i)))
  choose R C hC hc using fun u => J.exception hd (fun i => old (xs i)) (F u) U
  let U' (u : BitString p) (y : BitString j) (t : Fin j) := R u && U y t
  let D' (u : BitString p) (a : BitString n) (t : Fin j) :=
    D (glue a (origin j) u) t ^^ (R u && C u a t)
  have hd' (u : BitString p) (a b : BitString n) (hab : J.Same a b) : D' u a = D' u b := by
    funext t
    simp only [D',hD _ _ (J.same_extend hab (origin j) (origin j) u),hC u a b hab]
  choose e hs he using fun u => h d hd (fun i => old (xs i)) (U' u) (D' u) (hd' u)
  refine ⟨Equiv.ofBijective (controlled e C)
    (Finite.injective_iff_bijective.mp (controlled_injective e C)),?_,?_⟩
  · intro a
    have hh := J.same_extend (hs (tag a) (old a))
      (shift (C (tag a) (old a)) (aux a)) (aux a) (tag a)
    rw [glue_unpack] at hh
    exact hh
  intro a i t
  have hx : D (glue (old a) (origin j) (tag a)) = D a := by
    have hu : J.Same (old a) (old a) := fun _ => ⟨rfl,rfl⟩
    have hh := hD _ _ (J.same_extend hu (origin j) (aux a) (tag a))
    rwa [glue_unpack] at hh
  have hz : aux (shift (controlled e C a) (xs i)) t =
      (aux (shift a (xs i)) t ^^ C (tag a) (old a) t) := by
    simp only [aux_shift,controlled,aux_glue,shift,Bool.xor_assoc]
  change (J.extend p).base (shift (controlled e C a) (xs i)) t = _
  simp only [extend,write,offset,hz]
  simp only [old_shift,tag_shift,controlled,old_glue,tag_glue,he,U',D',hx]
  simp only [write,offset,Bool.and_assoc,Bool.and_left_comm]
  exact bit_exception _ _ _ _ _ _ _ (fun hne => congrFun (hc (tag a) (old a) i hne) t)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
