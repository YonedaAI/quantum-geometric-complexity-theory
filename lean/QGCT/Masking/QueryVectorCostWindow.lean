module

public import QGCT.Masking.QueryVectorCorrectionCost

/-!
# A single pricing window uniform in fields, physical sites and editing budgets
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


open QGCT.TensorPricing
open scoped Kronecker

variable {P X Y : Type*} [PseudoMetricSpace P]
    {N c r d : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

variable {v : ℝ} {d₀ r₀ u : ℕ}

/-- The exponent window is a numerical condition, independent of the
finite field, tensor degree, circuit family, geometry and auxiliary matrix. -/
structure Window (n r : ℕ) (v : ℝ) (d₀ : ℕ) : Prop where
  growth : 1<v
  exact_cost : ∀ d k z a c : ℕ, k+d₀≤d → 0<d →
    2*z ≤ (2^n)^d → shortfall ((2^n)^d) z ^ 2 ≤ remainder n (r+1)^(d-k) →
    0<c → (a:ℝ)*c≤v^(d-k) → Nat.clog 2 (z^a*c) = (n*d-1)*a + Nat.clog 2 c

theorem price_window (hn : 0<n) (r : ℕ) : ∃ v d₀, Window n r v d₀ := by
  obtain ⟨v,hv,d₀,hh⟩ := stable_price_window n r hn
  exact ⟨v,d₀,hv,hh⟩

theorem remainder_anti {l r : ℕ} (hle : l≤r) : remainder n r ≤ remainder n l :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hle _)) (by positivity)

theorem Family.rounded (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {A : Q × Fin n ≃ Fin N} {q : Mode} {f g : BooleanFunction n} {z : ℕ}
    (hz : z ∈ benchmark h A q k f g) (hu : 2*z ≤ (2^n)^H.index)
    (hw : Window n r₀ v d₀) (hd : k+d₀≤H.index)
    (hx : r₀ + Noise.edits (π ∘ E.write (T a)) f + Noise.edits (σ ∘ E.write (T b)) g ≤ r)
    {w : ℕ} (hp : 0<w) (hv : (u:ℝ)*w ≤ v^(H.index-k)) :
    Nat.clog 2 (z^u*w) = (n*H.index-1)*u + Nat.clog 2 w := by
  have hi : 0 < H.index := by rw [Subgroup.index_eq_card];exact Nat.card_pos
  apply hw.exact_cost H.index k z u w hd hi hu _ hp hv
  have hh := hT.benchmark_lower h he hπ hσ hz
  apply hh.trans
  exact pow_le_pow_left₀ (remainder_nonneg ..) (remainder_anti (by omega)) _

variable [Fintype X] [Fintype Y]

theorem Family.context_price (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {f g : BooleanFunction n} (e : Equiv.Perm (BitString n)) (hm : ∀ x, f x = g (e x))
    (hw : Window n r₀ v d₀) (hd : k+d₀≤H.index)
    (hx : r₀ + Noise.edits (π ∘ E.write (T a)) f + Noise.edits (σ ∘ E.write (T b)) g ≤ r)
    (A : Q × Fin n ≃ Fin N) (q : Mode) (x y : P) (Z : Matrix X Y ℂ)
    (hp : 0<Z.rank) (hv : (u:ℝ)*Z.rank ≤ v^(H.index-k)) :
    let C := dist x y * (((n*H.index-1)*u + Nat.clog 2 Z.rank : ℕ) : ℝ)
    IsLeast (correctionCosts h A q k f g (binaryContext x y u Z)) C ∧
      IsLeast (correctionCosts h A q k f g (wholeContext x y u Z)) C := by
  have hh := hT.benchmark_bounds h he hπ hσ e hm A q
  have hs : IsLeast (benchmark h A q k f g) (sInf (benchmark h A q k f g)) :=
    ⟨hh.1,fun _ hw => Nat.sInf_le hw⟩
  have ht := hT.rounded h he hπ hσ hs.1 (hh.2.2.trans (Nat.sub_le ..)) hw hd hx hp hv
  simpa only [ht] using contextual_minimum h hs x y u Z

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
