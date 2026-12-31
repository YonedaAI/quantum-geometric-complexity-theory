module

public import QGCT.Quantum.SatWeaveContext

/-!
# The information released at a single gate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

variable {op : signature.Op} {v : Fin (signature.Arity op) → Signal Ω}
    (D : ∀ i, Context μ s (v i))

structure Step (f : Signal Ω) where
  out : Context μ s f
  fresh : Finset (Signal Ω)
  exactCost : out.Accurate
  tiny : ∀ w ∈ fresh, μ.price w ≤ 2*s
  propagate : ∀ x y, (∀ w ∈ fresh, w x = w y) →
    (∀ i, (D i).control x = (D i).control y) → out.control x = out.control y
  limit : fresh.card ≤ 4
  route : fresh = ∅ → out.control = (fun _ => false) ∨ ∃ i, out.control = (D i).control
  balance : s*fresh.card + out.value ≤ ∑ i, (D i).value

def bits := ∑ i, (D i).links
def load := ∑ i, (D i).weight

lemma value_sum :
    (∑ i, (D i).value) = 5 * load D + 4*s * bits D := by
  simp only [Context.value,sum_add_distrib,← mul_sum,load,bits]

lemma load_bound : load D ≤ 2*s := by
  have h := sum_le_sum (s:=univ) fun i _ => (D i).bound
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (arity_le_two op))

lemma price_zero (h : bits D = 0) : μ.price (applyOp op v) ≤ load D := by
  refine (μ.gate op v).trans (sum_le_sum fun i _ => ?_)
  have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_univ _)
  exact (congrArg μ.price ((D i).plain hi false)).symm.trans_le ((D i).small _)

lemma single_control (h : bits D = 1) :
    ∃ i, ∀ j, j ≠ i → (D j).links = 0 := by
  unfold bits at h
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne (by decide))
  have hz := sum_erase_add univ (fun j => (D j).links) hi
  have he' : ∑ j ∈ univ.erase i, (D j).links = 0 := by omega
  exact ⟨i,fun j hj => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    he' j (mem_erase.mpr ⟨hj,mem_univ _⟩)⟩

lemma free_step (h : μ.price f ≤ s) (h₀ : 5*μ.price f ≤ ∑ i, (D i).value) :
    Nonempty (Step D f) := by
  refine ⟨⟨Context.free h,∅,Context.free_accurate _,by simp,fun _ _ _ _ => rfl,
    by simp,fun _ => .inl rfl,?_⟩⟩
  simpa only [Context.free_value,card_empty,Nat.mul_zero,zero_add] using h₀

lemma raise_step (h : s < 2*μ.price f) (A : Finset (Signal Ω))
    (hn : A.Nonempty) (hl : A.card ≤ 4)
    (hs : ∀ w ∈ A, μ.price w ≤ 2*s)
    (he : ∀ x y, (∀ w ∈ A, w x = w y) →
      (∀ i, (D i).control x = (D i).control y) → f x = f y)
    (hb : s*A.card + 4*s ≤ 5*load D + 4*s*bits D) :
    Nonempty (Step D f) :=
  ⟨⟨Context.raised h,A,Context.raised_accurate _,hs,he,hl,fun e => (hn.ne_empty e).elim,
    by rw [Context.raised_value,value_sum];exact hb⟩⟩

end QGCT.Quantum.SatWeave
