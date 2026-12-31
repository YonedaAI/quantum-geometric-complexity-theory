module

public import QGCT.Masking.QueryPairsNetwork

/-!
# Detectability at unbounded order reduces to membership

For two cycles a table can ever be detected precisely if some XOR
of two translates is absent from the forbidden XOR family. The
entropy of that finite family bounds the order. Every two-cycle
detection also gives a one-cycle detection at twice the order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram

variable {n s p q : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}

def Visible (F : Finset (BooleanFunction n)) (x : BooleanFunction n) : Prop :=
  ∃ a b, pairTable x a b ∉ family F

theorem Gains.visible (h : Gains F q x) : Visible F x := by
  obtain ⟨a,b,hp⟩ := gains_iff.mp h
  exact ⟨a,b,hp.out⟩

theorem Visible.gains (h : Visible F x) (hq : #(family F)+1 ≤ 2^q) : Gains F q x := by
  obtain ⟨a,b,hh⟩ := h
  exact gains_iff.mpr ⟨a,b,(queries_iff hh).mp (sparse_upper hh hq)⟩

theorem visible_iff : Visible F x ↔ ∃ q, Gains F q x := by
  refine ⟨fun h => ⟨#(family F),h.gains Nat.lt_two_pow_self⟩,?_⟩
  rintro ⟨_,h⟩
  exact h.visible

theorem pair_mem (h : x ∈ cloud F) (a b : BitString n) : pairTable x a b ∈ family F := by
  obtain ⟨g,hg,c,rfl⟩ := mem_cloud.mp h
  refine mem_family.mpr ⟨g,hg,shift c a,shift c b,?_⟩
  funext y
  simp only [pairTable,translates,Noise.shift_assoc]

theorem Visible.out (h : Visible F x) : x ∉ cloud F := by
  obtain ⟨a,b,hh⟩ := h
  exact fun hx => hh (pair_mem hx a b)

theorem pull_pair {p : BooleanFunction n → ℂ} (hp : Expansion q p) (a b : BitString n) :
    Expansion (2*q) (fun f => p (pairTable f a b)) := by
  induction hp with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | supported p S hs hh =>
    apply Expansion.supported _ (S.image (shift a) ∪ S.image (shift b))
    · rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans hs) (card_image_le.trans hs))
    intro f g h
    apply hh
    intro y hy
    simp only [pairTable,translates,h _ (mem_union_left _ (mem_image_of_mem (shift a) hy)),
      h _ (mem_union_right _ (mem_image_of_mem (shift b) hy))]

theorem Gains.ordinary (h : Gains F q x) : Possible (cloud F) x (2*q) := by
  obtain ⟨a,b,hp⟩ := gains_iff.mp h
  obtain ⟨p,hp,hx,hf⟩ := hp.polynomial
  exact polynomial_possible (pull_pair hp a b) ⟨hx,fun f hh => hf _ (pair_mem hh a b)⟩

def cost (s : ℕ) := (Nat.log 2 s + 16)*s

theorem counts (hn : 0 < n) (hs : 2*n ≤ s) :
    #(cloud (Table.circuits n s))+1 ≤ 2^cost s ∧
    #(family (Table.circuits n s))+1 ≤ 2^cost s := by
  have hl := Leading.count (by omega : n+1 ≤ s) (Nat.pow_log_le_self 2 (by omega : s ≠ 0))
    (Nat.lt_pow_succ_log_self (by decide) _)
  have hh : Table.circuits n s ⊆ cloud (Table.circuits n s) := fun _ => own_cloud
  constructor
  · exact hl.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold cost; nlinarith))
  apply ((family_card _).trans
    (Nat.mul_le_mul_right _ ((card_le_card hh).trans hl))).trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold cost; nlinarith)

theorem complete (hn : 0 < n) (hs : 2*n ≤ s) (hq : cost s ≤ q) :
    (Gains (Table.circuits n s) q x ↔ Visible (Table.circuits n s) x) ∧
    (Possible (cloud (Table.circuits n s)) x q ↔ x ∉ cloud (Table.circuits n s)) := by
  obtain ⟨hc,hf⟩ := counts hn hs
  exact ⟨⟨Gains.visible,fun h => (h.gains hf).mono hq⟩,
    ⟨Possible.out,fun h => (queries_iff h).mp ((sparse_upper h hc).trans hq)⟩⟩

end Coherent.Pairs

end QGCT.Masking
