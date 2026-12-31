module

public import QGCT.Gap.PairProtected

/-!
# Equality in the guarded dependence bound

At equality every use count is at most two. Every gate
which sees any positive capacity consumes exactly two
units and is either outside all corridors or immediately
downstream from a single-use guarded input.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Net

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {α : Type} [DecidableEq α]
variable {I : Finset α} {R : α → α → α → Prop} {P : Net I R} {u x y z r : α}

variable {H : Finset α}

structure Saturated (P : Net I R) (H : Finset α) (r : α) : Prop where
  guarded : P.Protected H
  used : P.Used r
  fresh : r ∉ I
  budget : 2*(P.gates.card+1) ≤ 2*I.card + H.card

def spent (P : Net I R) (H : Finset α) (z : α) := ∑ x ∈ P.args z, P.capacity H x

def demand (P : Net I R) (H : Finset α) (z : α) :=
  (if z ∈ P.exterior then 1 else 0) + ((H \ P.forks) ∩ P.args z).card

namespace Saturated

variable (h : P.Saturated H r)
include h

theorem load_eq :
    (∑ z ∈ P.gates, P.spent H z) = 2*(H \ P.forks).card + 2*P.exterior.card ∧
    (∑ x ∈ P.all, P.overload x) = 0 ∧
    (∑ z ∈ P.gates, P.spent H z) + 2*(H ∩ P.forks).card =
      4*(∑ x ∈ P.all, P.excess x) + 2*P.exterior.card := by
  have hc := h.guarded.capacity_lower h.used h.fresh
  have hb := P.capacity_upper h.guarded.subset
  have he := h.used.budget
  have hd : (H \ P.forks).card + (H ∩ P.forks).card = H.card :=
    card_sdiff_add_card_inter _ _
  have hs := h.budget
  unfold spent
  omega

theorem degree (hx : x ∈ P.all) : P.degree x ≤ 2 := by
  have hh := (sum_eq_zero_iff_of_nonneg (s:=P.all) (f:=P.overload)
    (fun _ _ => Nat.zero_le _)).mp h.load_eq.2.1 x hx
  unfold overload at hh
  omega

theorem fork_degree (hx : x ∈ P.forks) : P.degree x = 2 :=
  le_antisymm (h.degree (mem_forks.mp hx).1) (mem_forks.mp hx).2

theorem pointwise (hx : x ∈ P.all) :
    P.capacity H x * P.degree x + 2*(if x ∈ H ∩ P.forks then 1 else 0) +
      2*P.overload x = 4*P.excess x + 2*(if x ∈ P.exterior then 1 else 0) := by
  refine (sum_eq_sum_iff_of_le (P.capacity_le (H:=H))).mp ?_ x hx
  have hh (D : Finset α) (hd : D ⊆ P.all) :
      (∑ x ∈ P.all, if x ∈ D then 1 else 0) = D.card := by
    rw [← sum_filter,show P.all.filter (· ∈ D) = D from by
      ext x; exact mem_filter.trans ⟨And.right,fun hx => ⟨hd hx,hx⟩⟩]
    simp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    hh (H ∩ P.forks) (fun _ hx => P.inp (h.guarded.subset (mem_inter.mp hx).1)),
    hh P.exterior (fun _ hx => P.node (mem_exterior.mp hx).1),h.load_eq.2.1,
    mul_zero,add_zero,← capacity_sum]
  exact h.load_eq.2.2

theorem exterior_degree (hz : z ∈ P.exterior) : P.degree z = 1 := by
  obtain ⟨hg,hn⟩ := mem_exterior.mp hz
  have hh : z ∉ H := fun he => P.fresh _ hg (h.guarded.subset he)
  have he := h.pointwise (P.node hg)
  have hd := h.degree (P.node hg)
  simp [capacity,hh,hn,hz,overload,excess] at he
  omega

theorem ordinary_degree (hx : x ∈ H \ P.forks) : P.degree x = 1 := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
  have hm := P.inp (h.guarded.subset hi)
  have hu : 0 < P.degree x := card_pos.mpr
    (h.used.parent hm (fun he => h.fresh (he ▸ h.guarded.subset hi)))
  have he : ¬ 2 ≤ P.degree x := fun he => hn (mem_forks.mpr ⟨hm,he⟩)
  omega

theorem demands : ∑ z ∈ P.gates, P.demand H z = P.exterior.card + (H \ P.forks).card := by
  have he : P.gates.filter (· ∈ P.exterior) = P.exterior := by
    ext z
    exact mem_filter.trans ⟨And.right,fun hz => ⟨(mem_exterior.mp hz).1,hz⟩⟩
  unfold demand
  rw [sum_add_distrib,← sum_filter,he,sum_const,smul_eq_mul,mul_one,← sum_degrees]
  congr 1
  simpa using sum_congr rfl (s₁:=H \ P.forks) (fun _ hx => h.ordinary_degree hx)

theorem gate_le (hz : z ∈ P.gates) : 2*P.demand H z ≤ P.spent H z := by
  unfold demand spent
  by_cases hn : ((H \ P.forks) ∩ P.args z).Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨hi,he⟩ := mem_inter.mp hu
    obtain ⟨hm,hf⟩ := mem_sdiff.mp hi
    have hv := unique_of_not_fork (mem_users.mpr ⟨hz,he⟩) hf
    obtain ⟨ha,hb,hc⟩ := h.guarded.parent hm hv
    have hh : (H \ P.forks) ∩ P.args z = {u} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr hu)
      intro v hv
      obtain ⟨hh,he⟩ := mem_inter.mp hv
      exact mem_singleton.mpr (hb _ (mem_sdiff.mp hh).1 he)
    simpa only [ite_eq_right ha,hh,card_singleton,zero_add,mul_one] using hc
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,add_zero]
  split
  · rename_i hh
    have hu := sum_le_sum (s:=P.args z) (fun _ hx => exterior_capacity h.guarded.subset hh hx)
    obtain ⟨a,b,hne,hm,_⟩ := P.valid _ hz
    simpa [hm,card_pair hne] using hu
  simp

theorem gate_eq (hz : z ∈ P.gates) : 2*P.demand H z = P.spent H z := by
  refine (sum_eq_sum_iff_of_le (fun _ hm => h.gate_le hm)).mp ?_ z hz
  rw [← mul_sum,h.demands,h.load_eq.1]
  omega

end Saturated

end QGCT.Gap.Net
