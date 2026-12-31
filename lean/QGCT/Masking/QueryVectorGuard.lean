module

public import QGCT.Masking.QueryVectorHybrid

/-!
# A translated control block hides the active addresses from the reference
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

/-- A family indexed by the last tag can differ from one fixed oracle
at each query label for at most one value of the tag. -/
def Disjoint (L : I → BitString p) (f : I → Bool) (U : BitString p → I → Bool) :=
  ∀ y i, y ≠ L i → U y i = f i

def Variation (p : ℕ) (u : (I → Bool) → ℝ) (δ : ℝ) :=
  ∀ (L : I → BitString p) (f : I → Bool) (U V : BitString p → I → Bool),
    Disjoint L f U → Disjoint L f V → |(∑ y, u (U y)) - (∑ y, u (V y))| ≤ δ

theorem sum_glue (w : BitString (n+(j+p)) → ℝ) :
    ∑ x, w x = ∑ a : BitString n, ∑ z : BitString j, ∑ y : BitString p, w (glue a z y) := by
  rw [sum_blocks,sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_blocks,sum_comm]
  rfl

variable (J : Encoder n j) (U V : Payload j)
    (T : Reader I (n+(j+p)) j 1) (a : BitString n) (z : BitString j)

def Reader.fallback (i : I) := T.read i (fun _ => J.base (shift a (old (T.site i))))

theorem Reader.away :
    Disjoint (fun i => tag (T.site i)) (T.fallback J a)
      (fun y => T.row ((J.extend p).write U) (fun _ => glue a z y)) := by
  intro y i hi
  apply congrArg (T.read i)
  funext t r
  simp [Encoder.write,Encoder.offset,Encoder.extend,hit,Noise.shift_to_zero,hi]

variable {δ : ℝ} {u : (I → Bool) → ℝ}

theorem single_guard (h : Variation p u δ) :
    |(∑ x : BitString (n+(j+p)), u (T.row ((J.extend p).write U) (fun _ => x))) -
      (∑ x : BitString (n+(j+p)), u (T.row ((J.extend p).write V) (fun _ => x)))| ≤
        δ/2^p * 2^(n+(j+p)) := by
  rw [sum_glue,sum_glue,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hh (x : BitString n) :
      |(∑ z : BitString j, ∑ y : BitString p, u (T.row ((J.extend p).write U)
        (fun _ => glue x z y))) -
       (∑ z : BitString j, ∑ y : BitString p, u (T.row ((J.extend p).write V)
        (fun _ => glue x z y)))| ≤ (2:ℝ)^j * δ := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_card_nsmul _ _ _ (fun z _ =>
      h _ _ _ _ (T.away J U x z) (T.away J V x z))).trans_eq
    simp [BitString]
  apply (sum_le_card_nsmul _ _ _ (fun a _ => hh a)).trans_eq
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem guard (h : Variation p u δ) (R : Reader I (n+(j+p)) j c) :
    |R.observed ((J.extend p).write U) u - R.observed ((J.extend p).write V) u| /
      (2^(n+(j+p)))^c ≤ c*δ/2^p := by
  rw [div_le_iff₀ (by positivity),mul_div_assoc]
  exact hybrid _ _ u _ (fun T => single_guard J U V T h) R

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
