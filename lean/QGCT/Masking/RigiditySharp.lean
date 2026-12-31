module

public import QGCT.Masking.RigidityAddresses

/-!
# The exact signed-translation cutoff

At and above the cutoff a Boolean addressing pair has matching joint
samples, with one involution per sample, yet no signed translation.
This makes the same cutoff sharp for three distinct hypotheses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity QGCT.Moments

variable {n k d : ℕ}

/-- Translation without permission to complement the output. -/
def IsTranslate (f g : BooleanFunction n) : Prop :=
  ∃ a : BitString n, f = g ∘ shift a

theorem exists_nontranslate (hn : d + Nat.clog 2 (d+1) ≤ n) :
    ∃ f g : BooleanFunction n, SampleAgreement f g d ∧ ¬ IsTranslate f g := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  have he : Fintype.card (Option (Fin d)) ≤ Fintype.card (BitString p) := by
    simpa [BitString] using
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 (d+1) ≤ p by omega)
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨_,_,address_match tag id,?_⟩
  rintro ⟨a,ha⟩
  apply exceptional_not_translation tag id (fun _ => rfl) a
  rw [ha]
  funext x
  simp [Variant]

theorem exists_non_signedTranslate (hn : d + Nat.clog 2 (d+2) ≤ n) :
    ∃ f g : BooleanFunction n, SampleAgreement f g d ∧ ¬ SignedTranslate f g := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  have he : Fintype.card (Option (Fin d)) < Fintype.card (BitString p) := by
    simp [BitString]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 (d+2) ≤ p by omega)
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le he.le
  have hns : ¬ Function.Surjective tag := fun h => he.not_ge (Fintype.card_le_of_surjective _ h)
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨y,hy⟩ := hns
  exact ⟨_,_,address_match tag id,exceptional_not_signed tag id (fun _ => rfl) (y := y) (fun j => (hy j).symm)⟩

/-- Sharp threshold from the single tensor of order `2*k`. -/
theorem signed_rigidity_iff (n : ℕ) (hk : 0 < k) :
    (∀ f g : BooleanFunction n, EvenAgreement f g k → SignedTranslate f g) ↔
      n < 2*k + Nat.clog 2 (2*k+2) := by
  constructor
  · intro hu
    by_contra! hn
    obtain ⟨f,g,h,he⟩ := exists_non_signedTranslate hn
    exact he (hu f g (h.agreement _ le_rfl))
  exact fun hn _ _ => even_rigidity hk hn

theorem signed_through_iff (n : ℕ) (hk : 0 < k) :
    (∀ f g : BooleanFunction n, Agreement f g (2*k) → SignedTranslate f g) ↔
      n < 2*k + Nat.clog 2 (2*k+2) := by
  constructor
  · intro hu
    by_contra! hn
    obtain ⟨f,g,h,he⟩ := exists_non_signedTranslate hn
    exact he (hu f g h.agreement)
  exact fun hn _ _ h => even_rigidity hk hn (h _ le_rfl)

theorem signed_sample_iff (n : ℕ) (hk : 0 < k) :
    (∀ f g : BooleanFunction n, SampleAgreement f g (2*k) → SignedTranslate f g) ↔
      n < 2*k + Nat.clog 2 (2*k+2) := by
  constructor
  · intro hu
    by_contra! hn
    obtain ⟨f,g,h,he⟩ := exists_non_signedTranslate hn
    exact he (hu f g h)
  exact fun hn _ _ h => even_rigidity hk hn (h.agreement _ le_rfl)

end QGCT.Masking
