module

public import QGCT.Masking.RigidityLift
public import QGCT.Moments.Circuits

/-!
# Rigidity of a single even moment tensor below the cutoff

If a pair has matching order-`2*k` tensors but no signed translation
between them, the flag of the lift has a shortest product description.
The spectral relations force its length to be at least `2*k+2`, and
the fiber bound forces the extra logarithmic number of input bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments

variable {n k : ℕ} {f g : BooleanFunction n}

/-- Translation on the input cube, optionally complemented at the output. -/
def SignedTranslate (f g : BooleanFunction n) : Prop :=
  ∃ a : BitString n, ∃ b : Bool, f = Variant g a b

theorem SignedTranslate.symm (h : SignedTranslate f g) : SignedTranslate g f := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a,b,?_⟩
  funext x
  have he : shift a (shift a x) = x := by funext; simp [shift]
  simp [Variant,he]

theorem SignedTranslate.even (h : SignedTranslate f g) (k : ℕ) : EvenAgreement f g k := by
  obtain ⟨a,b,rfl⟩ := h
  intro xs
  change moment (fun x => (g ∘ shift a) x ^^ b) xs = _
  rw [moment_complement_even,moment_translate]

theorem SignedTranslate.size_le (h : SignedTranslate f g) : size f ≤ size g + n + 1 := by
  obtain ⟨a,b,rfl⟩ := h
  exact variant_size g a b

namespace Rigidity

theorem relation_long (hk : 0 < k) (h : EvenAgreement f g k) (S : Finset (BitString n))
    (hs : S ⊆ spectrum f) (hr : (system f g).Relation S) : 2*k+2 ≤ S.card := by
  apply no_short_relation hk h S hs
  · have he := hr (fun _ => false,true,false)
    simp only [block,system,lifted,Bool.false_and,chi_origin,zs_true,zs_false,one_mul,
      mul_one,prod_const] at he
    rcases Nat.even_or_odd S.card with hh|hh
    · exact hh
    rw [hh.neg_one_pow] at he
    contradiction
  · intro a
    simpa [block,system,lifted] using hr (a,false,false)
  · simpa [block,system,lifted] using hr (fun _ => false,false,true)

theorem obstruction_width (hk : 0 < k) (h : EvenAgreement f g k)
    (hn : ¬ SignedTranslate f g) : 2*k + Nat.clog 2 (2*k+2) ≤ n := by
  have hn' : ¬ (system f g).Realizes (spectrum f) := by
    intro hr
    obtain ⟨a,b,he⟩ := realizes_variant hk h hr
    exact hn ⟨a,b,funext he⟩
  obtain ⟨S,hs⟩ := (system f g).exists_minimal _ hn'
  have hu := hs.bound (by positivity : (2 : ℤ)^n ≠ 0)
    (selector_expansion hk h) (selector_sq _ _) (selector_sum _ _)
    (fun i hi => by rw [selector_corr hk h]; exact mul_ne_zero (by decide) ((mem_spectrum _ _).mp hi))
  apply threshold_le_of_length (relation_long hk h S hs.1 hs.2.1)
  simpa [Domain,BitString,pow_add] using hu

end Rigidity

theorem even_rigidity (hk : 0 < k) (hn : n < 2*k + Nat.clog 2 (2*k+2))
    (h : EvenAgreement f g k) : SignedTranslate f g := by
  by_contra hh
  exact hn.not_ge (Rigidity.obstruction_width hk h hh)

theorem even_iff_signedTranslate (hk : 0 < k) (hn : n < 2*k + Nat.clog 2 (2*k+2)) :
    EvenAgreement f g k ↔ SignedTranslate f g :=
  ⟨even_rigidity hk hn,fun hh => hh.even k⟩

theorem rigid_size (hk : 0 < k) (hn : n < 2*k + Nat.clog 2 (2*k+2))
    (h : EvenAgreement f g k) :
    size f ≤ size g + n + 1 ∧ size g ≤ size f + n + 1 :=
  ⟨(even_rigidity hk hn h).size_le,(even_rigidity hk hn h).symm.size_le⟩

end QGCT.Masking
