module

public import QGCT.Masking.OddLower
public import QGCT.Masking.Subcritical

/-!
# Simultaneous price and circuit separation at the doubled order

Fixing the value of a hidden mask at zero discards only half the
tables. Even after discarding all masks below the circuit threshold,
at least a quarter remain. Maximizing the price among these functions
yields both lower bounds for a single pair, with involutive matching
on every sample of length at most twice the coefficient count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.BooleanSemantics QGCT.Voting QGCT.Batch
open Cslib.Circuits.Boolean (interpretation)

variable {n m k : ℕ}

theorem complexity_pad_eq (hn : 0 < n) (p : ℕ) (f : BooleanFunction n) :
    complexity interpretation (single (pad p f)) = complexity interpretation (single f) := by
  refine le_antisymm (complexity_pad p f) ?_
  let e : Fin (n+p) → Fin n := Fin.append id (fun _ => ⟨0,hn⟩)
  have he : (fun x : BitString n => pad p f (x ∘ e)) = f := by
    funext x
    have hh : front n p (x ∘ e) = x := by
      funext i
      simp [front,e]
    exact congrArg f hh
  simpa only [he] using complexity_select (pad p f) e

theorem anchored_hard_count (hm : 8 ≤ m) :
    2^(2^m-2) ≤ (Set.range (@anchored m) ∩ hardBases m).ncard := by
  have he := Set.ncard_union_add_ncard_inter (Set.range (@anchored m)) (hardBases m)
  rw [Set.ncard_range_of_injective anchored_injective,card_freeMask] at he
  have hu := Set.ncard_le_card (Set.range (@anchored m) ∪ hardBases m)
  rw [show Nat.card (BooleanFunction m) = 2^(2^m) by
    simp [Nat.card_eq_fintype_card,BooleanFunction,BitString]] at hu
  have h4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show 2+(m-2) = m by omega]
  have ht : 2^1 ≤ 2^(m-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 2^(3 * 2^(m-2)) ≤ 2^(2^m-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : 2^(2^m-1) = 2^(2^m-2)*2 := by
    rw [← pow_succ,show 2^m-2+1 = 2^m-1 by omega]
  have hh := hardBases_card hm
  omega

theorem many_odd_hard (hm : 8 ≤ m) (hfit : k*m+m ≤ n) :
    ∃ g : BooleanFunction n, complexity interpretation (single g) ≤ oddCost m k ∧
      2^(2^m-2) ≤ {f : BooleanFunction n | SampleAgreement f g (2*k) ∧
        2^m/(4*m) ≤ complexity interpretation (single f)}.ncard := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨b,hb⟩ := exists_power_word m
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hfit
  refine ⟨pad p (oddBit b 0 k), (complexity_pad _ _).trans (complexity_oddBit b hb 0 k),?_⟩
  have hc := anchored_hard_count hm
  rw [← Set.ncard_image_of_injective _ (oddMasked_injective b 0 k),
    ← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨_,⟨_,⟨⟨f,rfl⟩,hf⟩,rfl⟩,rfl⟩
  refine ⟨?_,?_⟩
  · apply SampleAgreement.pad
    have ha := odd_sample_agreement b 0 k (anchored f) (fun _ => false) (anchored_zero _)
    rwa [oddMasked_false] at ha
  · rw [complexity_pad_eq (by omega)]
    have hl := hard_base_cost hf
    have hu := complexity_le_oddMasked_add_one b 0 k (anchored f)
    omega

/-- A single pair satisfying both lower bounds at every admissible
arity, including hidden tables with padding. -/
theorem odd_gap (hm : 8 ≤ m) (hfit : k*m+m ≤ n) :
    ∃ f g : BooleanFunction n, SampleAgreement f g (2*k) ∧
      complexity interpretation (single g) ≤ oddCost m k ∧
      2^m/(4*m) ≤ complexity interpretation (single f) ∧
      ∀ s : ℕ, classExponent n s < 2^m-2 → (s : ℝ) < maximumPrice {f} := by
  obtain ⟨g,hg,hc⟩ := many_odd_hard hm hfit
  let S := {f : BooleanFunction n | SampleAgreement f g (2*k) ∧
    2^m/(4*m) ≤ complexity interpretation (single f)}
  have hs : S.Nonempty := (Set.ncard_pos (Set.toFinite S)).mp ((by positivity : 0 < 2^(2^m-2)).trans_le hc)
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _) hs
  refine ⟨f,g,hf.1,hg,hf.2,fun s he => ?_⟩
  by_contra! hn
  let T := {u : BooleanFunction n | maximumPrice {u} ≤ (s : ℝ)}
  have hst : S ⊆ T := fun u hu => (hmax u hu).trans hn
  have ht : T.ncard ≤ 2 ^ classExponent n s := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact class_card n s
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) he).not_ge
    (hc.trans ((Set.ncard_mono hst).trans ht))

end QGCT.Masking
