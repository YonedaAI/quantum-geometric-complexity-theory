module

public import QGCT.Gap.FullTrade

/-!
# Lower bounds for simultaneous outputs with a parity readout

The requested outputs can be arbitrary Boolean functions, with
any overlap and arbitrary shared computation. If r of them XOR
to full parity then the binary and equal-cost bounds lose at
most r−1 mergers. This transfer is sharp for disjoint blocks.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k : ℕ} {ι : Type*} {S : Finset ι} {F : ι → Bit n}

def readout (S : Finset ι) (F : ι → Bit n) : Bit n := fun x => parityOn S (fun i => F i x)

theorem append_readout (S : Finset ι) (hs : S.Nonempty) (F : ι → Bit n)
    (p : Program signature n k) (hp : ∀ i ∈ S, F i ∈ available interpretation p) :
    ∃ l, ∃ q : Program signature n l, available interpretation p ⊆ available interpretation q ∧
      readout S F ∈ available interpretation q ∧ l = k + 4*(S.card-1) ∧
      ∀ w, q.cost w = p.cost w + pairPrice w * (S.card-1) := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨l,q,hq,hg,hl,hc⟩ := ih hn (fun j hj => hp j (mem_insert_of_mem hj))
      obtain ⟨r,hr,hf,hw⟩ := append_pair q (hq (hp i (mem_insert_self _ _))) hg
      have he : readout (insert i S) F = fun x => F i x ^^ readout S F x :=
        funext fun _ => parityOn_insert hi _
      have hh := card_pos.mpr hn
      rw [he,card_insert_of_notMem hi]
      refine ⟨_,r,hq.trans hr,hf,by omega,?_⟩
      intro w
      rw [hw,hc,add_assoc,← Nat.mul_succ,show (S.card - 1).succ = S.card+1-1 by omega]
    have hm := hp i (mem_insert_self _ _)
    rw [not_nonempty_iff_eq_empty.mp hn,insert_empty_eq]
    have he : readout {i} F = F i := funext fun _ => parityOn_singleton _ _
    rw [he]
    exact ⟨_,p,Set.Subset.rfl,hm,by simp,fun _ => by simp⟩

theorem readout_program (hs : S.Nonempty) (hf : readout S F = parity n)
    (p : Program signature n k) (hp : ∀ i ∈ S, F i ∈ available interpretation p) :
    3*(n-S.card) ≤ p.cost Branch.binary ∧
      4*(n-S.card) ≤ p.cost Branch.binary + p.cost notCost := by
  obtain ⟨l,q,_,hg,_,hc⟩ := append_readout S hs F p hp
  rw [hf] at hg
  have hb := binary_program hg
  have h₁ := combined_program hg
  rw [hc,show pairPrice Branch.binary = 3 by rfl] at hb
  rw [hc,hc,show pairPrice Branch.binary = 3 by rfl,show pairPrice notCost = 1 by rfl] at h₁
  have := card_pos.mpr hs
  omega

theorem readout_lower (hs : S.Nonempty) (hf : readout S F = parity n)
    {U : Pool n} (hu : ∀ i ∈ S, F i ∈ U) : 4*(n-S.card) ≤ poolCost U := by
  obtain ⟨p,hp⟩ := poolCost_spec U
  have ht := (readout_program hs hf p (fun i hi => hp (hu i hi))).2
  rw [← paid_eq] at ht
  exact ht.trans (spent_le p)

theorem readout_weighted (hs : S.Nonempty) (hf : readout S F = parity n)
    (p : Program signature n k) (hp : ∀ i ∈ S, F i ∈ available interpretation p)
    {a b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    (3*a+b)*((n-S.card:ℕ):ℝ) ≤ a*(p.cost Branch.binary:ℝ) + b*(p.cost notCost:ℝ) := by
  obtain ⟨h₁,h₂⟩ := readout_program hs hf p hp
  have h₃ : 3*((n-S.card:ℕ):ℝ) ≤ (p.cost Branch.binary:ℝ) := by exact_mod_cast h₁
  have h₄ : 4*((n-S.card:ℕ):ℝ) ≤ (p.cost Branch.binary:ℝ)+(p.cost notCost:ℝ) := by
    exact_mod_cast h₂
  linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ha),mul_le_mul_of_nonneg_left h₄ hb]

end QGCT.Gap.Slices.Full
