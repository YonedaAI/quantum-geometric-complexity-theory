module

public import QGCT.Gap.TupleSquareTrace

/-!
# A finite exchange criterion without prices in the test

After selecting an arity, one batch size works for every
table and every requested factor. Test only helper runs
using at most five times the square root of the label count
per copy. The single-copy promise is itself a finite run.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


open Filter

def Test (V : Table (n+4*d) (4*d)) (N c : ℕ) : Prop :=
  Regular V ∧ Binary V ∧
  (∃ a ≤ volume d, Terminal.Helpers (Set.range V) (Set.range V) 1 a) ∧
  Terminal.Helpers (Set.range V) (Set.range V) N c ∧ c ≤ 5*N*width d

def Compress (n N b : ℕ) : Prop :=
  ∀ d, 5 ≤ d → d ≤ n/2+5 → ∀ V : Table (n+4*d) (4*d), ∀ c,
    Test V N c → ∃ a, Terminal.Helpers (Set.range V) (Set.range V) 1 a ∧ N*a ≤ b*c

theorem compress (hs : Scalar n b) (N : ℕ) : Compress n N (2*b+12) := by
  rintro d hd _ V c ⟨h,h₀,_,hr,_⟩
  obtain ⟨a,ha,he⟩ := Terminal.optimum h.paid Set.Subset.rfl 1
  rw [batchCost_one,one_mul,h.card,← area_eq] at he
  have hh := simulate hs hd h h₀ hr
  rw [he,Nat.add_sub_cancel] at hh
  exact ⟨a,ha.1,hh⟩

theorem eventually_test (hd : 5 ≤ d) {V : Table (n+4*d) (4*d)} (h : Window V) :
    ∀ᶠ N in atTop, ∃ c, Test V N c := by
  let S := Set.range V
  have ha : (Set.range V).ncard = area d := h.regular.card.trans (area_eq _).symm
  have hu := (Terminal.exact_single h.regular.paid Set.Subset.rfl (volume d)).mp
    (h.cost.trans_eq (by rw [ha,add_comm]))
  obtain ⟨C,hC⟩ := bounded_overhead S
  filter_upwards [eventually_ge_atTop C] with N hn
  have he : C ≤ N*width d :=
    hn.trans (Nat.le_mul_of_pos_right _ ((by decide : 0 < 1024).trans_le (width_large hd)))
  have hh := mul_le_mul_of_nonneg_left h.high (Nat.cast_nonneg N)
  have hm : (C:ℝ) ≤ N*(width d:ℝ) := by exact_mod_cast he
  have hl := (hC N).2
  unfold S at hl
  have hb : (batchCost (Set.range V) N:ℝ) ≤ 5*N*(width d:ℝ) + N*(area d:ℝ) := by
    linarith only [hh,hm,hl]
  have ht := (Terminal.exact_batch h.regular.paid Set.Subset.rfl N (5*N*width d)).mp
    (by rw [ha]; exact_mod_cast hb)
  obtain ⟨c,hc,hr⟩ := ht
  exact ⟨c,h.regular,h.binary,hu,hr,hc⟩

def Ready (n N : ℕ) : Prop :=
  0 < N ∧ ∀ d, 5 ≤ d → d ≤ n/2+5 → ∀ V : Table (n+4*d) (4*d), Window V → ∃ c, Test V N c

theorem all_ready (n : ℕ) : ∀ᶠ N in atTop, Ready n N := by
  have hh : ∀ᶠ N in atTop, ∀ i : Fin (n/2+6), ∀ V : Table (n+4*i.val) (4*i.val),
      5 ≤ i.val → Window V → ∃ c, Test V N c := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro V
    by_cases h : 5 ≤ i.val ∧ Window V
    · exact (eventually_test h.1 h.2).mono (fun _ ht _ _ => ht)
    exact Eventually.of_forall fun _ hi hv => (h ⟨hi,hv⟩).elim
  filter_upwards [hh,eventually_gt_atTop 0] with N hN hp
  exact ⟨hp,fun d hd hu V hv => hN ⟨d,by omega⟩ V hd hv⟩

end Excess

end Cells

end QGCT.Gap.Tuple