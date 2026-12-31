module

public import QGCT.Masking.QueryVectorScreenCost

/-!
# Two even orders and two support tests as first coefficients at a single place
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

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix
open scoped PowerSeries.WithPiTopology

variable {I : Type*} {c : ℕ} {F G : BitString n → BitString j}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

    (P : Place K)

open PowerSeries
variable {A W D : ℕ → ℕ} {u a : ℝ}

def distance (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) :=
  ‖coeff (degree P) (probeFactor h s (test ∘ R.row F) P) -
    coeff (degree P) (probeFactor h t (test ∘ R.row G) P)‖ / ((2:ℝ)^n)^c

variable (ho : Magnitude.active H P) (hi : Nat.gcd H.index (degree P) = 1)

include ho hi in
theorem distance_eq (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) :
    distance h s t P R test F G =
      |R.observed F (sign ∘ test) - R.observed G (sign ∘ test)| / (2^n)^c := by
  rw [distance,R.local_coeff h s F ho,R.local_coeff h t G ho,hi,pow_one,pow_one,
    neg_sub_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

def atOrder (F G : BitString n → BitString j) (c d : ℕ) (ε : ℝ) :=
  ∀ i : Fin j, ∀ xs : Fin d → BitString n,
    distance h s t P (channel n c i) (parity_at xs) F G ≤ ε

include ho hi in
theorem atOrder_iff (F G : BitString n → BitString j) (c d : ℕ) (ε : ℝ) :
    atOrder h s t P F G c d ε ↔ ∀ i, Near (wire F i) (wire G i) c d ε := by
  simp only [atOrder,Near,distance_eq h s t P ho hi,channel_parity,discrepancy]

def atSupport (k : ℕ) (v b : ℝ) (F G : BitString n → BitString j) :=
  distance h s t P (occupancy G (sampleSize k v n)) (fun z => z ()) F G ≤ sampleError k b n

include ho hi in
theorem atSupport_iff (F G : BitString n → BitString j) (k : ℕ) (v b : ℝ) :
    atSupport h s t P k v b F G ↔ Survey k v b F G := by
  rw [atSupport,distance_eq h s t P ho hi,observed_occupied,observed_occupied,
    uncovered_empty,card_empty,Nat.cast_zero,sub_zero,div_le_iff₀ (by positivity),Survey]
  have he : 1-(#(uncovered F G):ℝ)/2^n =
      ((2:ℝ)^n-#(uncovered F G))/2^n := by
    rw [sub_div,div_self (by positivity)]
  have hp : (#(uncovered F G):ℝ) ≤ 2^n := by exact_mod_cast uncovered_le F G
  have hc := pow_le_pow_left₀ (sub_nonneg.mpr hp)
    (sub_le_self _ (Nat.cast_nonneg (α:=ℝ) #(uncovered F G))) (sampleSize k v n)
  rw [he,div_pow,le_div_iff₀ (by positivity),abs_of_nonpos (by linarith only [hc])]
  constructor <;> intro hh <;> linarith only [hh]

def AtPlace (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) (F G : BitString n → BitString j) :=
  atOrder h s t P F G (shortCopies k v n) 4 (shortTolerance k b n) ∧
  atOrder h s t P F G 1 (4*D n) (1/b^n) ∧
  atSupport h s t P k v b F G ∧ atSupport h s t P k v b G F

include ho hi in
theorem atPlace_iff (k : ℕ) (v b : ℝ) (D : ℕ → ℕ) (F G : BitString n → BitString j) :
    AtPlace h s t P k v b D F G ↔ Screen k v b D F G := by
  rw [AtPlace,atOrder_iff h s t P ho hi,atOrder_iff h s t P ho hi,
    atSupport_iff h s t P ho hi,atSupport_iff h s t P ho hi]
  exact ⟨fun ⟨hs,hl,hu,hv⟩ => ⟨hu,hv,fun i => ⟨hs i,hl i⟩⟩,
    fun he => ⟨fun i => (he.individual i).1,fun i => (he.individual i).2,he.left,he.right⟩⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
