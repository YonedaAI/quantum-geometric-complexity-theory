module

public import QGCT.Gap.FullRestrict

/-!
# What a counterexample to four gates per eliminated input would require

A smallest counterexample has no unused operation. A primary
negation must have a second reader, and every restriction must
remove fewer than four gates. The induction needs only these
three local consequences of minimality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h : Node n}
  {u f : Bit n} {a : Bool} {τ : BitString n → BitString n}

structure Critical (I : Finset (Bit n)) (D : Finset (Node n)) (f : Bit n)
    : Prop extends Essential I D f where
  independent : Independent I
  sensitive : Sensitive I f
  size : 2 ≤ I.card
  other : ∀ u ∈ I, Node.flip u ∈ D → ∃ b ∈ D, u ∈ b.args ∧ b ≠ .flip u
  few : ∀ u ∈ I, ∀ a τ, Restrict I u a τ → (lost D τ).card ≤ 3

theorem induction_lower (hc : ∀ (I : Finset (Bit n)) D f, ¬Critical I D f)
    (hi : Independent I) (hs : Sensitive I f) (hf : f ∈ Span I D) :
    4*(I.card-1) ≤ D.card := by
  suffices ∀ k, ∀ (J : Finset (Bit n)) (T : Finset (Node n)) (z : Bit n),
      T.card = k → Independent J → Sensitive J z → z ∈ Span J T → 4*(J.card-1) ≤ k by
    exact this _ I D f rfl hi hs hf
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro J T z hk hj hz he
    by_contra! hl
    have hn : 2 ≤ J.card := by omega
    apply hc J T z
    refine ⟨⟨he,?_⟩,hj,hz,hn,?_,?_⟩
    · intro U hu hf'
      by_contra hh
      have hu' := card_lt_card (show U ⊂ T from ⟨hu,hh⟩)
      have := ih U.card (by omega) J U z rfl hj hz hf'
      omega
    · intro v hv hh
      by_contra! ho
      have he' := switch_span he (hz.ne_input hj hn hv) ho
      have ht := card_erase_lt_of_mem hh
      have hm := ih _ (ht.trans_le hk.le) _ _ _ rfl (hj.switch hv) (hz.switch hj hv) he'
      rw [switch_card hj hv] at hm
      omega
    intro v hv b σ hu
    by_contra! hh
    have ht := project_card T σ
    have hm := ih (project T σ).card (by omega) _ _ _ rfl
      (hj.subset (erase_subset v J)) (hu.sensitive hz) (hu.span he)
    rw [card_erase_of_mem hv] at hm
    omega

namespace Critical

variable (c : Critical I D f)
include c

theorem active : D.Nonempty := by
  by_contra! hd
  subst D
  exact c.sensitive.not_source c.independent c.size (span_empty c.generates)

theorem output_free (hu : u ∈ I) (ht : Restrict I u a τ) : ¬Forced τ f := by
  have ht' : 0 < (I.erase u).card := by rw [card_erase_of_mem hu]; have := c.size; omega
  exact (ht.sensitive c.sensitive).not_fixed (c.independent.subset (erase_subset _ _)) ht'

theorem next (hu : u ∈ I) (ht : Restrict I u a τ) (hg : g ∈ D) (hf : Forced τ g.out) :
    ∃ b ∈ D, g.out ∈ b.args := c.used hg fun h => c.output_free hu ht (h.symm ▸ hf)

theorem third_unique (hu : u ∈ I) (ht : Restrict I u a τ)
    {b d : Node n} (hg : g ∈ lost D τ) (hh : h ∈ lost D τ) (hne : g ≠ h)
    (hb : b ∈ lost D τ) (hbg : b ≠ g) (hbh : b ≠ h)
    (hd : d ∈ lost D τ) (hdg : d ≠ g) (hdh : d ≠ h) : b = d := by
  by_contra hbd
  have he : ({b,d,g,h} : Finset (Node n)) ⊆ lost D τ := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hb,hd,hg,hh⟩
  have hc : ({b,d,g,h} : Finset (Node n)).card = 4 := by
    simp [hbd,hbg,hbh,hdg,hdh,hne]
  have := (card_le_card he).trans (c.few u hu a τ ht)
  omega

end Critical

end QGCT.Gap.Slices.Full
