module

public import QGCT.Gap.InversionBoundary

/-!
# All optimal integer gate budgets for NOT-only prices

Put B=max(1,ceil(h/2)), t=h+1−2^floor(log₂(h+1)). For t>0 the
attaining positive budgets are precisely the multiples of B. At t=0
they are precisely the positive budgets at least B−1.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n h b : ℕ} {S : Pool n} {p : SubmodPrice n b}

theorem full_budget_dvd (heq : decrease (panel S) = h) (ht : excess h = slots h)
    (hb : 0 < b) (hp : Achieves S p) : slots h ∣ b := by
  have hs := slots_pos h
  by_cases hl : slots h ≤ 1
  · rw [show slots h = 1 by omega]
    exact one_dvd _
  obtain ⟨hu,hw⟩ := plateau_left ht
  obtain ⟨hn,he⟩ := (Achieves.units heq hb).mp hp
  have hv : (level h+1)*b ≤ p.value S := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [he,ht]
    exact le_of_eq (by ring)
  let r := decreaseTo (panel S)
  have hr := isDescentRank_decreaseTo (panel S)
  have hm : Monotone r := fun _ _ h => hr.monotone h
  have hfit : RankFits r S := fun _ _ hxy he => panel_le.mp (hr.preserves_eq hxy he)
  have hr' (x) : r x ≤ h := (decreaseTo_le_decrease _ x).trans heq.le
  rw [← even_card h]
  apply (loss_deficit h hn hb hm).rigidity (t := 1) (by decide)
    (by rw [even_card]; omega) (loss_full h hn hb hm)
  intro A ha hc
  rw [one_mul,even_card]
  exact boundary_loss hn hb hm hr' hfit hv ha (cuts_valid (by omega) ha)
    hs (by omega) hw

theorem zero_budget_lower (heq : decrease (panel S) = h) (ht : excess h = 0)
    (hb : 0 < b) (hp : Achieves S p) : slots h ≤ b+1 := by
  by_cases hl : slots h ≤ 1
  · omega
  obtain ⟨k,hk,hw,hu⟩ := plateau_right ht (by omega)
  obtain ⟨hn,he⟩ := (Achieves.units heq hb).mp hp
  have hv : (k+1)*b ≤ p.value S := by
    apply Nat.le_of_mul_le_mul_right _ (slots_pos h)
    rw [he,ht,add_zero,hk]
    exact le_of_eq (by ring)
  let r := decreaseTo (panel S)
  have hr := isDescentRank_decreaseTo (panel S)
  have hm : Monotone r := fun _ _ h => hr.monotone h
  have hfit : RankFits r S := fun _ _ hxy he => panel_le.mp (hr.preserves_eq hxy he)
  have hr' (x) : r x ≤ h := (decreaseTo_le_decrease _ x).trans heq.le
  have ha (A : Finset ℕ) (ha : A ⊆ evenCuts h) (hc : A.card = 2) :
      1 ≤ lossOfCuts p r A := by
    have hh := boundary_loss hn hb hm hr' hfit hv ha (cuts_valid (by omega) ha)
      (show 0 < slots h-1 by omega) (by omega) (by omega)
    by_contra! hz
    rw [show lossOfCuts p r A = 0 by omega,mul_zero] at hh
    omega
  have hh := (loss_deficit h hn hb hm).pair_bound ha (show evenCuts h ⊆ evenCuts h by rfl)
  rw [even_card] at hh
  exact hh.trans (Nat.add_le_add_right (loss_full h hn hb hm) _)

theorem zero_tree (ht : excess h = 0) (hb : 0 < b) (hl : slots h ≤ b+1) :
    min (treeCharge b h) (treeCharge b (2*b)) = level h * b := by
  by_cases hu : slots h ≤ b
  · have hh : h ≤ 2*b := (slots_cover _).trans (by omega)
    have hp := level_le h
    have ht' : h = 2^level h - 1 := by unfold excess at ht; omega
    have hw : 2^level h ≤ 2*b := (pow_slots h).trans (by omega)
    rw [min_eq_left ((tree_strict b).monotone hh)]
    exact (congrArg (treeCharge b) ht').trans (tree_dyadic hb hw)
  obtain ⟨k,hk,hw,hh⟩ := plateau_right ht (by omega)
  have hv := tree_endpoint hb (m := k) (h := 2*b) (by omega) (by omega) (by omega)
  rw [min_eq_right ((tree_strict b).monotone (show 2*b ≤ h by omega)),hv,hk,Nat.succ_mul k b]
  omega

theorem zero_budget_upper (heq : decrease (panel S) = h) (ht : excess h = 0)
    (hb : 0 < b) (hl : slots h ≤ b+1) :
    ∃ p : SubmodPrice n b, Achieves S p := by
  obtain ⟨xs,_,hc,he⟩ := exists_strict_chain_decrease (panel S)
  have hx : xs.IsChain (· ≤ ·) := hc.imp fun _ _ h => h.le
  refine ⟨cappedPrice b hx,(Achieves.units heq hb).mpr
    ⟨(capped_inversion b hx).notOnly,?_⟩⟩
  change min (treeCharge b (drops xs S)) (treeCharge b (2*b)) * slots h = _
  rw [show drops xs S = h from he.trans heq,zero_tree ht hb hl,ht,add_zero]
  ring

theorem inversion_budget_iff (heq : decrease (panel S) = h) (hb : 0 < b) :
    (∃ p : SubmodPrice n b, Achieves S p) ↔
      if excess h = 0 then slots h ≤ b+1 else slots h ∣ b := by
  split
  · next ht =>
      exact ⟨fun ⟨_,hp⟩ => zero_budget_lower heq ht hb hp,zero_budget_upper heq ht hb⟩
  next ht =>
    rcases (excess_slots h).eq_or_lt with he | hl
    · constructor
      · rintro ⟨p,hp⟩
        exact full_budget_dvd heq he hb hp
      rintro ⟨j,rfl⟩
      obtain ⟨p,hp,hu⟩ := capped_certificate heq
      refine ⟨scalePrice p j,(Achieves.units heq hb).mpr ⟨hp.scale j,?_⟩⟩
      simp only [scalePrice,hu]
      ring
    exact inversion_budget heq (by omega) hl hb

end QGCT.Gap.Slices
