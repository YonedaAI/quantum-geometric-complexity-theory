module

public import QGCT.Catalog.SATCoinMean

/-!
# A common hard SAT distribution against adaptive randomized machines

For each length at least 86016 a single explicit test set forces a
time–space lower bound on every finite-state probabilistic machine
using CSLib's closed fair-coin semantics. Both the movement and the
success probability are averaged over inputs and random choices.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

theorem threshold (hm : 86016 ≤ m) : 8*factor m ≤ m := by
  unfold factor
  by_cases hs : m.size ≤ 17
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4096 (Nat.add_le_add_right hs 4)).trans hm
  have hp : ∀ i : ℕ, 17 ≤ i → 4096*(i+5) ≤ 2^i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hu := (hp (m.size-1) (by omega)).trans (Nat.lt_size.mp (by omega : m.size-1 < m.size))
  rw [← Nat.mul_assoc,show m.size+4 = m.size-1+5 by omega]
  exact hu

def Limited (P : MultiTapePTM k Bool Q) (T S : ℕ) (A : Finset (List Bool)) : Prop :=
  ∀ x ∈ A, P.toNTM.RunsInTime x T ∧ P.toNTM.RunsInSpace x S

theorem tested (H : Limited P T S (Parity.exam d p q)) : Bounds P d p q T S := by
  have he (z : Point d) : input p q z ∈ Parity.exam d p q :=
    mem_image_of_mem _ (mem_univ _)
  exact ⟨fun z => (H _ (he z)).1,fun z => (H _ (he z)).2⟩

theorem distribution (hm : 86016 ≤ m) :
    ∃ A : Finset (List Bool), A.card = 2^(4*Parity.size m) ∧
      (∀ x ∈ A, x.length = m) ∧
      ∀ {k : ℕ} {Q : Type} [Finite Q] (P : MultiTapePTM k Bool Q) (T S : ℕ),
        Limited P T S A → Reliable P T A →
        (m : ℝ)^2 ≤ 8192*(m.size+4 : ℝ)*((costBits k Q T S : ℝ)*meanMoves P T A) ∧
        m^2 ≤ 8192*(m.size+4)*(costBits k Q T S*T) := by
  have hv := threshold hm
  obtain ⟨p,q,he,hg⟩ := Parity.every_length hv
  refine ⟨Parity.exam (2*Parity.size m) p q,?_,fun _ hx => (exam_length hx).trans he,?_⟩
  · rw [exam_card,← pow_add]
    congr 1
    omega
  intro k Q _ P T S H hr
  have hd : 16 ≤ 2*Parity.size m := by have := (size_bounds hv).1; omega
  refine ⟨?_,conversion hv hg ((tested H).product hd ((reliable ..).mp hr))⟩
  have hu := conversion_real hv hg (mean_bound (tested H) hd hr)
  unfold Parity.scale at hu
  push_cast at hu
  exact hu

theorem slice [Finite Q] (hm : 86016 ≤ m)
    (h : ∀ x : List Bool, x.length = m → P.toNTM.RunsInTime x T ∧
      P.toNTM.RunsInSpace x S ∧ 2/3 ≤ chance P T x) :
    m^2 ≤ 8192*(m.size+4)*(costBits k Q T S*T) := by
  have hv := threshold hm
  obtain ⟨p,q,he,hg⟩ := Parity.every_length hv
  have hh (z : Point (2*Parity.size m)) := h (input p q z) ((word_length z.1 z.2).trans he)
  have H : Bounds P (2*Parity.size m) p q T S :=
    ⟨fun z => (hh z).1,fun z => (hh z).2.1⟩
  exact conversion hv hg (H.product (by have := (size_bounds hv).1; omega)
    (sufficient fun z => (hh z).2.2))

theorem decider [Finite Q] {t s : ℕ → ℕ}
    (h : P.DecidesWithBoundedErrorInTimeAndSpace encBits sat.language
      (fun x => t x.length) (fun x => s x.length)) (hm : 86016 ≤ m) :
    m^2 ≤ 8192*(m.size+4)*(costBits k Q (t m) (s m)*t m) := by
  apply slice (P := P) hm
  intro x hx
  subst m
  exact ⟨(P.runsInTime_toNTM_iff).mpr (h x).1,(h x).2⟩


end Coins

end QGCT.Catalog.Split
