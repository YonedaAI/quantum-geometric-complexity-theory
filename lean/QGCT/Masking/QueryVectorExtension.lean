module

public import QGCT.Masking.QueryVectorAvoid

/-!
# Simultaneous hardness for every extension and every admitted output decoder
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

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ}

def loss (n k r : ℕ) := n+1+classExponent n k+(n+1)*r

def weak (n k r : ℕ) := {g : BooleanFunction n | ¬ HardBall g k k r}

theorem weak_bound (n k r : ℕ) : (weak n k r).ncard ≤ 2^loss n k r := by
  have hd : Fintype.card (BitString n × Bool) ≤ 2^(n+1) := by
    rw [Fintype.card_prod,rows,Fintype.card_bool,pow_succ]
  let v := fun (j : BitString n × Bool) h => Variant h j.1 j.2
  have hc : {g : BooleanFunction n | Cheap k g}.ncard ≤ 2^classExponent n k := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card ..
  apply le_trans _ (buffer_card (r:=r) _ v hc hd)
  apply Set.ncard_mono
  intro f hf
  by_contra hx
  apply hf
  intro a b y hy
  rw [variant_edits] at hy
  have hh : (k:ℝ) < maximumPrice {y} := lt_of_not_ge fun h =>
    hx (Dense.contained {g | Cheap k g} v (j:=(a,b)) h hy)
  exact ⟨Nat.cast_lt (α:=ℝ) |>.mp (hh.trans_le (maximum_complexity _)),hh⟩

/-- No prescribed cheap predicate can be recovered on the hidden face
as the restriction of a table near either low-cost class. -/
def Protected (φ : BitString j → BitString n) (L : Set (BooleanFunction j))
    (k r : ℕ) (U : Payload j) :=
  ∀ π ∈ L, ∀ g : BooleanFunction n, g ∘ φ = π ∘ U → HardBall g k k r

def failures (φ : BitString j → BitString n) (L : Set (BooleanFunction j)) (k r : ℕ) :=
  (L.toFinset ×ˢ (weak n k r).toFinset).biUnion fun z =>
    univ.filter fun U : Payload j => z.1 ∘ U = z.2 ∘ φ

theorem failure_count (φ : BitString j → BitString n) (L : Set (BooleanFunction j))
    (hL : ∀ π ∈ L, SpreadOut π p) (k r : ℕ) :
    #(failures φ L k r) ≤ L.ncard * 2^loss n k r * p^(2^j) := by
  apply (card_biUnion_le.trans (sum_le_sum (fun z hz =>
    compose_count (hL _ (Set.mem_toFinset.mp (mem_product.mp hz).1)) (z.2 ∘ φ)))).trans
  rw [sum_const,card_product,nsmul_eq_mul,Set.toFinset_card,Set.toFinset_card,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (weak_bound ..))

theorem protect (φ : BitString j → BitString n) (L : Set (BooleanFunction j))
    (hL : ∀ π ∈ L, SpreadOut π p)
    (he : 2^d * (L.ncard * 2^loss n k r * p^(2^j)) ≤ (2^j)^(2^j)) :
    ∃ T : BitString d → Payload j, Additive T ∧
      ∀ x, x ≠ origin d → Protected φ L k r (T x) := by
  obtain ⟨T,hT,ht⟩ := avoid (failures φ L k r)
    ((Nat.mul_le_mul_left _ (failure_count φ L hL k r)).trans he)
  refine ⟨T,hT,fun x hx π hπ g hg => ?_⟩
  by_contra hn
  apply ht x hx
  exact mem_biUnion.mpr ⟨(π,g),mem_product.mpr ⟨Set.mem_toFinset.mpr hπ,
    Set.mem_toFinset.mpr hn⟩,mem_filter.mpr ⟨mem_univ _,hg.symm⟩⟩

variable {φ : BitString j → BitString n} {L : Set (BooleanFunction j)}
    {π : BooleanFunction j} {U : Payload j}

theorem Protected.compose (h : Protected φ L k r U) (hf : F ∘ φ = U) (hπ : π∈L) :
    HardBall (π ∘ F) k k r :=
  h π hπ _ (by rw [Function.comp_assoc,hf])

theorem Protected.write {J : Encoder n j} (h : Protected J.embed L k r U) (hπ : π∈L) :
    HardBall (π ∘ J.write U) k k r := h.compose (J.recover _) hπ

theorem Protected.pair {J : Encoder n j} {V W : Payload j}
    (h : Protected J.embed L k r (add V W)) (hπ : π∈L) :
    HardBall (π ∘ add (J.write V) (J.write W)) k k r := by
  apply h.compose _ hπ
  funext x
  exact congrArg₂ shift (congrFun (J.recover V) x) (congrFun (J.recover W) x)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
