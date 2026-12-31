module

public import QGCT.Comparison.Transfer
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Exact spectral levels

The reachable levels form an initial interval of natural numbers.
All of them have infinitely many representatives. A level is the
number of successful tests on a record with different output bits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

def level (s : Bool) (i : ℕ) (w : Word) :=
  if bit i (false :: w) = bit i (true :: w) then 0 else score s w

def band (s : Bool) (i : ℕ) := Set.range (level s i)

theorem level_poly (s : Bool) (i : ℕ) :
    ComputableInPolyTime (level s i) encBits encUnary := by
  have hb := bit_poly i
  have hs := score_poly s
  polytime [level]

theorem level_le (s : Bool) (i : ℕ) (w : Word) : level s i w ≤ score s w := by
  unfold level
  split <;> simp

theorem same_source (s : Bool) (i : ℕ) (x : Word) (k t : ℕ) :
    level s i (encode x x k t) = 0 := by
  simp only [level,bit,List.tail_cons,src_false,src_true,left_code,right_code,ite_true]

theorem zero_mem (s : Bool) (i : ℕ) : 0 ∈ band s i :=
  ⟨_,same_source s i [] 0 0⟩

variable {s : Bool} {A : Set Word} {i k : ℕ} {x y : Word}

theorem Decides.at_record (hi : Decides i A) (w : Word) (b : Bool) :
    bit i (b :: w) = true ↔ done i w = true ∧ src (b :: w) ∈ A := by
  rw [bit,Bool.and_eq_true,decide_eq_true_iff,List.tail_cons]
  apply and_congr_right
  intro h
  apply hi.sound
  rw [done,Bool.and_eq_true] at h
  cases b
  · rw [src_false]; exact h.1
  rw [src_true]; exact h.2

theorem Compatible.symm (h : Compatible s k x y) : Compatible s k y x :=
  ⟨fun he => (h.1 he).symm,h.2.2.1,h.2.1,fun j hj => (h.2.2.2 j hj).symm⟩

theorem Decides.repeats (hi : Decides i A) (hx : x ∈ A) (hy : y ∉ A)
    (hc : Compatible s k x y) :
    ∀ᶠ t in atTop, level s i (encode x y k t) = k := by
  filter_upwards [hc.complete,hi.total x,hi.total y] with t ht hx' hy'
  rw [level,ite_eq_right,ht]
  rw [Bool.eq_iff_iff,hi.at_record,hi.at_record]
  simp [done,hx,hy,hx',hy']

theorem Decides.witness (hi : Decides i A) (hk : 0 < k) (hb : k ∈ band s i) :
    ∃ x ∈ A, ∃ y ∉ A, Compatible s k x y := by
  obtain ⟨w,rfl⟩ := hb
  unfold level at *
  split at hk
  · omega
  next hn =>
    rw [ite_eq_right hn]
    have hc := accepted hk
    rw [Bool.eq_iff_iff,hi.at_record,hi.at_record,src_false,src_true] at hn
    by_cases hx : left w ∈ A
    · have hy : right w ∉ A := fun hy => hn (by simp [hx,hy])
      exact ⟨_,hx,_,hy,hc⟩
    have hy : right w ∈ A := by by_contra hy; exact hn (by simp [hx,hy])
    exact ⟨_,hy,_,hx,hc.symm⟩

theorem Decides.initial (hi : Decides i A) (hb : k ∈ band s i) {j : ℕ} (hj : j ≤ k) :
    j ∈ band s i := by
  by_cases hk : k = 0
  · rw [show j = 0 by omega]
    exact zero_mem _ _
  obtain ⟨x,hx,y,hy,hc⟩ := hi.witness (by omega) hb
  obtain ⟨t,ht⟩ := (hi.repeats hx hy (hc.down hj)).exists
  exact ⟨_,ht⟩

theorem Decides.full (hi : Decides i A) (hn : ¬Easy s A) (k : ℕ) : k ∈ band s i := by
  obtain ⟨x,hx,y,hy,hc⟩ := split hn k
  obtain ⟨t,ht⟩ := (hi.repeats hx hy hc).exists
  exact ⟨_,ht⟩

theorem Decides.bound (hi : Decides i A) (h : Easy s A) : ∃ k, ∀ w, level s i w ≤ k := by
  obtain ⟨k,hk⟩ := h.agree
  refine ⟨k,fun w => ?_⟩
  by_contra! hlt
  obtain ⟨x,hx,y,hy,hc⟩ := hi.witness (Nat.zero_le _ |>.trans_lt hlt)
    (Set.mem_range_self (f := level s i) w)
  exact hy ((hk x y (hc.down hlt.le)).mp hx)

theorem Decides.finite_iff (hi : Decides i A) :
    (band s i).Finite ↔ Easy s A := by
  constructor
  · intro hf
    by_contra hn
    exact Set.infinite_univ (hf.subset fun k _ => hi.full hn k)
  intro h
  obtain ⟨k,hk⟩ := hi.bound h
  apply (Set.finite_Iic k).subset
  rintro _ ⟨w,rfl⟩
  exact hk w

theorem Decides.unbounded_iff (hi : Decides i A) :
    ¬Easy s A ↔ ∀ k : ℕ, k ∈ band s i := by
  refine ⟨hi.full,fun h he => ?_⟩
  exact Set.infinite_univ ((hi.finite_iff.mpr he).subset fun k _ => h k)

end QGCT.Comparison
