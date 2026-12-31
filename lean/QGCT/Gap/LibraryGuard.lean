module

public import QGCT.Voting.ClassSize

/-!
# A small set of wires protected by one global price

A single price charges at least s on every wire outside the set.
This simultaneously controls all gates whose inputs leave it.
The set contains every wire of optimal submodular price below s.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

structure Guard (U : Pool n) (s : ℕ) where
  budget : ℕ
  positive : 0 < budget
  price : SubmodPrice n budget
  high : ∀ f ∉ U, s*budget ≤ price.value {f}

theorem Guard.large (h : Guard U s) (he : ¬S ⊆ U) : s*h.budget ≤ h.price.value S := by
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp he
  exact (h.high f hn).trans (h.price.mono (Set.singleton_subset_iff.mpr hf))

theorem Guard.contains (h : Guard U s) (hs : maximumPrice S < s) : S ⊆ U := by
  by_contra hn
  have hp := (price_le_maximum h.price h.positive S).trans_lt hs
  have hh := (div_lt_iff₀ (Nat.cast_pos.mpr h.positive)).mp hp
  exact (not_lt_of_ge (h.large hn)) (by exact_mod_cast hh)

theorem Guard.inputs (h : Guard U s) (hs : 0 < s) : inputs n ⊆ U := by
  by_contra hn
  have hh := h.large hn
  rw [h.price.free] at hh
  exact (Nat.mul_pos hs h.positive).not_ge hh

theorem Guard.small (h : Guard U s) (hf : complexity interpretation (single f) < s) :
    f ∈ U := by
  by_contra hn
  exact (Nat.mul_lt_mul_of_pos_right hf h.positive).not_ge
    ((h.high _ hn).trans (h.price.circuit_bound f))

theorem small_guard (n s : ℕ) : ∃ U : Pool n, Nonempty (Guard U s) ∧
    Nat.card U ≤ 2^Voting.classExponent n s := by
  let M := 4*(s+1)
  let L := Nat.log 2 (M+n)*2+10
  have hM : 4 ≤ M := by unfold M; omega
  have hL : 1 ≤ L := by unfold L; omega
  obtain ⟨p,hp⟩ := Balance.abundance n hM hL (Voting.class_branch _)
  let U : Pool n := {f | p.value {f} < s*(L*(2*M+1))}
  have hb : 0 < L*(2*M+1) := Nat.mul_pos hL (by omega)
  refine ⟨U,⟨⟨_,hb,p,fun f hf => le_of_not_gt hf⟩⟩,?_⟩
  have hn : n ≤ 2^(L*M^2) := by
    apply (Nat.le_add_left n M).trans
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M+n)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by unfold L; omega : (Nat.log 2 (M+n)).succ ≤ L)
      (Nat.le_mul_of_pos_right L (by unfold M; positivity))
  change Nat.card {f : BooleanFunction n // p.value {f} < s*(L*(2*M+1))} ≤ 2^(L*M^2+1)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,pow_succ]
  refine le_trans (card_le_card ?_) (hp.trans (by omega))
  intro f hf
  have hh : p.value {f} < s*(L*(2*M+1)) := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [show M*(L*(2*M+1)) = 4*((s+1)*(L*(2*M+1))) by unfold M; ring]
  exact Nat.mul_lt_mul_of_pos_left
    (hh.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _))) (by decide)

end QGCT.Gap.Library
