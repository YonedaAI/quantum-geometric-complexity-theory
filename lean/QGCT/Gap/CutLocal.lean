module

public import QGCT.Gap.CutSymmetry
public import QGCT.Gap.BranchRate

/-!
# Local tests with arbitrary reusable reserves

Only binary gates count. Every lower bound here quantifies over
the entire auxiliary multiset, which may contain arbitrary pools
of functions but must return unchanged.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open Branch

variable {N c d : ℕ} {u : BooleanFunction m}

def Bound (f : BooleanFunction n) (N c : ℕ) : Prop :=
  ∀ ⦃Z : Multiset (Pool n)⦄ ⦃k⦄,
    Run (binRules n) (Z + N • {∅}) (Z + N • {{f}}) k → c ≤ k

theorem Bound.zero (f : BooleanFunction n) (N : ℕ) : Bound f N 0 := fun _ _ _ => Nat.zero_le _

theorem Bound.down (h : Bound f N c) (hd : d ≤ c) : Bound f N d :=
  fun _ _ hr => hd.trans (h hr)

theorem Bound.binary (h : Bound f N c) : c ≤ binCost {f} N := by
  apply h (Z := 0)
  simpa only [zero_add] using bin_spec {f} N

theorem Bound.batch (h : Bound f N c) : c + inversionCost {f} N ≤ batchCost {f} N :=
  (Nat.add_le_add_right h.binary _).trans (combined _ _)

theorem Bound.reserve (h : Bound f N c) (R : ℕ) : c ≤ reserveCost {f} R N := by
  obtain ⟨_,_,hr⟩ := reserve_spec {f} R N
  obtain ⟨_,_,he,_,hu⟩ := decompose hr
  exact (h he).trans ((Nat.le_add_right _ _).trans hu)

theorem Bound.restrict (h : Bound u N c) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) (hd : d ≤ (paid ρ {f}).card) :
    Bound f N (c+N*d) := by
  intro Z k hr
  obtain ⟨r,hh,hl⟩ := reduce_run (w := Branch.binary) (b := 1) hρ le_rfl le_rfl hr
  simp only [Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,project_empty,
    project_singleton (live_of_surjective he hu),he] at hh
  simp only [bill_add,bill_copies,paid_empty,card_empty,Nat.mul_zero,Nat.one_mul] at hl
  have := h hh
  have := Nat.mul_le_mul_left N hd
  omega

theorem Bound.project (h : Bound u N c) (hρ : Simple ρ) (he : f ∘ ρ = u)
    (hu : Function.Surjective u) : Bound f N c := by
  have hh : Bound f N (c+N*0) := h.restrict hρ he hu (Nat.zero_le _)
  rw [Nat.mul_zero,Nat.add_zero] at hh
  exact @hh

theorem Bound.first {f : BooleanFunction (n+1)} {x : BitString n}
    (hx : Strong x f) (hl : Bound (cof false f) N c) (hr : Bound (cof true f) N d) :
    Bound f N ((c+d+3*N+1)/2) := by
  intro Z t ht
  obtain ⟨l,r,a,b,hu,hv,ha,hb,hc⟩ := split_run ht
  simp only [view,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,side_empty,
    side_single] at hu hv
  have hm : Has Branch.Mixed x {f} := ⟨_,rfl,hx.mixed⟩
  have hs : Has Strong x {f} := ⟨_,rfl,hx⟩
  have h₁ := ha.each x
  have h₂ := hb.each x
  simp only [count_add,count_copies,mark,ite_true,hm,hs,
    show ¬Has Branch.Mixed x ∅ by simp [Has],show ¬Has Strong x ∅ by simp [Has],
    ite_false,Nat.mul_zero,Nat.mul_one] at h₁ h₂
  have := hl hu
  have := hr hv
  omega

end QGCT.Gap.Slices.Cut
