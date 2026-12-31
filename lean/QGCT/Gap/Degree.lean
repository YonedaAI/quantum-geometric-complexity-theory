module

public import QGCT.Gap.Path

/-!
# Operand counting and excess fanout

A gate with two distinct operands contributes exactly two uses. Every
wire except the final output has at least one use after trimming. The
difference controls both the number of forks and the cost of branching
in any specified subset of vertices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Net

open scoped Classical
open Finset

variable {α : Type} [DecidableEq α]

variable {I : Finset α} {R : α → α → α → Prop} {P : Net I R} {v x y z r : α}

def users (P : Net I R) (x : α) : Finset α := P.gates.filter fun z => x ∈ P.args z

def degree (P : Net I R) (x : α) := (P.users x).card

def forks (P : Net I R) : Finset α := P.all.filter fun x => 2 ≤ P.degree x

def excess (P : Net I R) (x : α) := P.degree x - 1

@[simp] theorem mem_users : z ∈ P.users x ↔ z ∈ P.gates ∧ x ∈ P.args z := mem_filter

@[simp] theorem mem_forks : x ∈ P.forks ↔ x ∈ P.all ∧ 2 ≤ P.degree x := mem_filter

theorem fork_excess (h : x ∈ P.forks) : 1 ≤ P.excess x := by
  have := (mem_forks.mp h).2
  unfold excess
  omega

theorem sum_degrees (P : Net I R) (U : Finset α) :
    ∑ x ∈ U, P.degree x = ∑ z ∈ P.gates, (U ∩ P.args z).card := by
  simp only [degree, users, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have he : U ∩ P.args z = U.filter (· ∈ P.args z) := by ext; simp
  rw [he, card_filter]

theorem total_degrees (P : Net I R) :
    ∑ x ∈ P.all, P.degree x = P.gates.card * 2 := by
  rw [sum_degrees]
  have he (z : α) (hz : z ∈ P.gates) : (P.all ∩ P.args z).card = 2 := by
    rw [inter_eq_right.mpr (fun _ hx => P.source hz hx)]
    obtain ⟨a,b,hne,hab,_⟩ := P.valid z hz
    rw [hab, card_pair hne]
  simpa using sum_congr (s₁ := P.gates) (s₂ := P.gates) rfl he

theorem all_card (P : Net I R) : P.all.card = I.card + P.gates.card :=
  card_union_of_disjoint (disjoint_left.mpr fun _ hi hg => P.fresh _ hg hi)

theorem unique_of_not_fork (hp : x ∈ P.users v) (hn : v ∉ P.forks) : P.Unique v x := by
  obtain ⟨hx, hv⟩ := mem_users.mp hp
  have h : (P.users v).card ≤ 1 :=
    Nat.le_of_not_gt (fun he => hn (mem_forks.mpr ⟨P.source hx hv, he⟩))
  exact ⟨hx, hv, fun z hz hu => card_le_one.mp h _ (mem_users.mpr ⟨hz, hu⟩) _ hp⟩

/-- All inputs must occur. Dead internal gates were removed by trimming. -/
structure Used (P : Net I R) (r : α) : Prop extends P.Trimmed r where
  input : ∀ x ∈ I, ∃ z ∈ P.gates, x ∈ P.args z

theorem Used.parent (h : P.Used r) (hx : x ∈ P.all) (hn : x ≠ r) :
    ∃ z, z ∈ P.users x := by
  simp only [mem_users]
  exact (P.mem_all.mp hx).elim (h.input x) (fun hg => h.used x hg hn)

theorem Used.budget (h : P.Used r) :
    (∑ x ∈ P.all, P.excess x) + I.card ≤ P.gates.card + 1 := by
  have hs (x : α) (hx : x ∈ P.all) :
      P.excess x + 1 ≤ P.degree x + if x = r then 1 else 0 := by
    by_cases he : x = r
    · simp [excess, he]
    have hp : 0 < P.degree x := card_pos.mpr (h.parent hx he)
    rw [ite_eq_right he]
    unfold excess
    omega
  have hu := sum_le_sum hs
  simp only [sum_add_distrib, total_degrees, sum_const, smul_eq_mul, mul_one] at hu
  have hl : (∑ x ∈ P.all, if x = r then 1 else 0) ≤ 1 := by simp [h.output]
  rw [all_card] at hu
  omega

theorem Used.fork_bound (h : P.Used r) : P.forks.card + I.card ≤ P.gates.card + 1 := by
  have he : P.forks.card ≤ ∑ x ∈ P.all, P.excess x := by
    apply le_trans _ (sum_le_sum_of_subset (f := P.excess)
      (show P.forks ⊆ P.all from filter_subset _ _))
    simpa using sum_le_sum (s := P.forks) (fun _ hx => fork_excess hx)
  exact (Nat.add_le_add_right he _).trans h.budget

end QGCT.Gap.Net
