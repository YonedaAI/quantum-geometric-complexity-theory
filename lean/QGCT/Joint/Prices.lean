module

public import QGCT.Joint.Parity

/-!
# The minimum price over all region sizes, codes and network geometries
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
variable {D : Type*} [PseudoMetricSpace D]

def prices (P : Place k) (x y : D) (f : Word → Bool) (n : ℕ) (b : Bool) : Set ℝ :=
  {q | ∃ (A E : Type) (_ : Fintype A) (_ : Fintype E)
    (V : E → Matrix A (Sector f n b) ℂ), Encodes V ∧ LocalRead k p P V ∧
      q ∈ networkPrices x y (cut V)}

theorem minimum {P : Place k} (hP : Odd (degree P)) (x y : D) (f : Word → Bool)
    (n : ℕ) (b : Bool) :
    IsLeast (prices k p P x y f n b) (dist x y * bits (width f n b)) := by
  constructor
  · let I := Sector f n b
    refine ⟨I,Unit,inferInstance,inferInstance,plain I,plain_encoding,
      fun _ _ => plain_recovers _,?_⟩
    have ht := (optimal_networkPrice x y (cut (plain I))).1
    rwa [twoSitePrice,plain_area] at ht
  rintro q ⟨A,E,ia,ie,V,he,hv,hq⟩
  have hs := he.size ((local_iff k p hP).mp hv)
  have hb := bits_mono Fintype.card_pos hs
  exact (mul_le_mul_of_nonneg_left hb dist_nonneg).trans ((optimal_networkPrice x y _).2 hq)

theorem strict_bits {a c : ℕ} (ha : 0 < a) (hc : a < c) : bits a < bits c :=
  div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast hc))
    (Real.log_pos (by norm_num))

theorem high_price {P : Place k} (hP : Odd (degree P)) {x y : D} (hd : 0 < dist x y)
    (d : ℕ) : ((n+1)^d < width f n b) ↔
      ∀ q ∈ prices k p P x y f n b, dist x y * (d * bits (n+1)) < q := by
  have hm := minimum k p hP x y f n b
  rw [←bits_pow]
  constructor
  · intro hh q hq
    exact (mul_lt_mul_of_pos_left (strict_bits (by positivity) hh) hd).trans_le (hm.2 hq)
  intro h
  by_contra! he
  exact (h _ hm.1).not_ge (mul_le_mul_of_nonneg_left (bits_mono Fintype.card_pos he) hd.le)

theorem complementary {P : Place k} (hP : Odd (degree P))
    (he : Encodes V) (hl : LocalRead k p P V)
    (S : Finset (BitString n)) (ht : Recovers V (probe (phase f n b) S))
    (i : Sector f n b) (x y : D) :
    (∀ M, Recovers V M) ∧
    IsLeast (networkPrices x y (cut V))
      (dist x y * (bits (width f n b) + bits (profile V i).rank)) := by
  exact ⟨(synthesis k p hP S).mp ⟨hl,ht⟩,
    he.split_price ((local_iff k p hP).mp hl) ht (probe_nonzero _ _) i x y⟩
end QGCT.Joint
