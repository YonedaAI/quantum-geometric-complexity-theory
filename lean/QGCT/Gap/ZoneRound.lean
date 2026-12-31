module

public import QGCT.Batch.Real

/-!
# Integer rounding for a simultaneous family of real gate scores

Round scaled values upward. A local square then fails by at most
one integer unit. The concave cardinality correction from the
abundance argument repairs all these failures at once.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Round

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Balance
open LinearRank (Rank GateBound)

variable {p : Rank (BooleanFunction n)} {M L : ℕ}

theorem paid_value (h : p.value (inputs n) = 0) (S : Pool n) :
    p.value (paid S) = p.value S := by
  apply le_antisymm (p.mono fun f hf => ((mem_paid _ _).mp hf).1)
  have hs : S ⊆ (paid S : Pool n) ∪ inputs n := by
    intro f hf
    by_cases he : f ∈ inputs n
    · exact Or.inr he
    exact Or.inl ((mem_paid _ _).mpr ⟨hf,he⟩)
  exact (p.mono hs).trans ((p.subadd _ _).trans (by rw [h,add_zero]))

def ticks (p : Rank (BooleanFunction n)) (L : ℕ) (A : Tables n) := ⌈(L:ℝ)*p.value A⌉₊

theorem ticks_mono (p : Rank (BooleanFunction n)) (L : ℕ) :
    Monotone (ticks p L) :=
  fun _ _ h => Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (p.mono (Finset.coe_subset.mpr h)) (Nat.cast_nonneg _))

theorem ticks_lower (p : Rank (BooleanFunction n)) (L : ℕ) (A : Tables n) :
    (L:ℝ)*p.value A ≤ ticks p L A := Nat.le_ceil _

theorem ticks_upper (p : Rank (BooleanFunction n)) (L : ℕ) (A : Tables n) :
    (ticks p L A:ℝ) < L*p.value A+1 :=
  Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (p.nonneg _))

theorem ticks_cross (p : Rank (BooleanFunction n)) (L : ℕ) (A : Tables n)
    (x y : BooleanFunction n) :
    ticks p L A + ticks p L (insert x (insert y A)) ≤
      ticks p L (insert x A) + ticks p L (insert y A) + 1 := by
  let B := insert x A
  let C := insert y A
  have hi : (A : Pool n) ⊆ (B : Pool n) ∩ (C : Pool n) :=
    Set.subset_inter (coe_subset.mpr (subset_insert _ _)) (coe_subset.mpr (subset_insert _ _))
  have hu : (↑(insert x (insert y A)) : Pool n) = (B : Pool n) ∪ (C : Pool n) := by
    ext f
    simp only [B,C,mem_coe,mem_insert,Set.mem_union]
    tauto
  have hs : p.value A + p.value (insert x (insert y A) : Tables n) ≤ p.value B + p.value C := by
    rw [hu,add_comm]
    exact (add_le_add le_rfl (p.mono hi)).trans (p.square _ _)
  have he : (ticks p L A:ℝ) + ticks p L (insert x (insert y A)) <
      ticks p L B + ticks p L C + (2:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L : (0:ℝ) ≤ L),
      ticks_upper p L A,ticks_upper p L (insert x (insert y A)),ticks_lower p L B,ticks_lower p L C]
  have hh : ticks p L A + ticks p L (insert x (insert y A)) <
      ticks p L B + ticks p L C + 2 := by exact_mod_cast he
  exact Nat.le_of_lt_succ hh

theorem squares (p : Rank (BooleanFunction n)) (M L : ℕ) :
    Squares (repair M 1 (ticks p L)) := by
  apply repair_squares
  · intro s _ x _
    exact (ticks_mono p L (subset_insert x s)).trans (Nat.le_succ _)
  intro s _ x _ y _
  exact (ticks_cross p L s x y).trans (Nat.le_succ _)

theorem paid_step (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (S : Pool n) :
    paid (insert (applyGate o v) S) ⊆ insert (applyGate o v) (paid S) := by
  intro f hf
  obtain ⟨hf,hn⟩ := (mem_paid _ _).mp hf
  exact mem_insert.mpr ((Set.mem_insert_iff.mp hf).imp_right fun h => (mem_paid _ _).mpr ⟨h,hn⟩)

theorem ticks_step (g : GateBound p 1) (h : p.value (inputs n) = 0)
    (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ S) :
    ticks p L (paid (insert (applyGate o v) S)) ≤ ticks p L (paid S) + L := by
  unfold ticks
  rw [paid_value h,paid_value h,← Nat.ceil_add_natCast (mul_nonneg (Nat.cast_nonneg _) (p.nonneg S))]
  apply Nat.ceil_mono
  have hs : p.value (insert (applyGate o v) S) ≤ p.value S + 1 := g.step S o v hv
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg L : (0:ℝ) ≤ L)

theorem repair_extends {X : Type*} [DecidableEq X] {A B : Finset X} {w : Finset X → ℕ}
    (ha : A ⊆ B) (hb : B.card ≤ A.card+1) (hw : w B ≤ w A+L) :
    repair M 1 w B ≤ repair M 1 w A + (L+2*M) := by
  by_cases hs : A.card < M
  · have ht : area M 1 B.card ≤ area M 1 A.card + 2*M := by
      have he := card_le_card ha
      rcases eq_or_lt_of_le he with h'|h'
      · rw [h']; omega
      rw [show B.card = A.card+1 by omega]
      simpa using area_upper (L := 1) hs
    unfold repair raw
    omega
  rw [saturated (le_of_not_gt hs)]
  exact (repair_le _).trans (Nat.le_add_right _ _)

def price (g : GateBound p 1) (h : p.value (inputs n) = 0) (M L : ℕ) :
    SubmodPrice n (L+2*M) where
  value S := repair M 1 (ticks p L) (paid S)
  mono := fun _ _ hs => (squares p M L).mono (paid_mono hs)
  free := by simp [paid_inputs,repair,raw,area,ticks,p.empty]
  submod S T := by
    rw [paid_union,paid_inter]
    exact (squares p M L).submodular _ _
  step S o v hv := repair_extends (paid_mono (Set.subset_insert _ _))
    ((card_le_card (paid_step o v S)).trans (card_insert_le _ _)) (ticks_step g h o v hv)

theorem cap (g : GateBound p 1) (h : p.value (inputs n) = 0) (M L : ℕ) (S : Pool n) :
    (price g h M L).value S ≤ M^2 := by
  simpa [price] using repair_le (M:=M) (L:=1) (k:=ticks p L) (paid S)

theorem lower (g : GateBound p 1) (h : p.value (inputs n) = 0) (M L : ℕ) (S : Pool n) :
    min ((M:ℝ)^2) (L*p.value S) ≤ ((price g h M L).value S:ℝ) := by
  have ht := ticks_lower p L (paid S)
  rw [paid_value h] at ht
  simp only [price,repair,raw,one_mul,Nat.cast_min,Nat.cast_add,Nat.cast_pow]
  exact min_le_min le_rfl (ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))

end QGCT.Gap.Library.Round
