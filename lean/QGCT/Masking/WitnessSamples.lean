module

public import QGCT.Masking.Witness
public import QGCT.Masking.Counting

/-!
# Passing translated samples through witness aggregation

Suppose a reindexing of all translations preserves the witness part
and matches the verifier outputs at the sampled points. Restriction
to zero witness translation matches the full vote vectors. Only
potentially active witnesses have to be sampled.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {n b D k ℓ : ℕ}

/-- Matching under shared translations, retaining the witness translation. -/
def WitnessMatch (n b : ℕ) (f g : BooleanFunction (n+b)) (D : ℕ) : Prop :=
  ∀ ℓ ≤ D, ∀ xs : Fin ℓ → BitString (n+b),
    ∃ e : Equiv.Perm (BitString (n+b)), Function.Involutive e ∧
      (∀ a, back n b (e a) = back n b a) ∧
      ∀ a i, f (shift a (xs i)) = g (shift (e a) (xs i))

/-- All verifier outputs outside the indicated witness set vanish. -/
def Supported (n : ℕ) (S : Finset (BitString b)) (f : BooleanFunction (n+b)) : Prop :=
  ∀ x : BitString n, ∀ w ∉ S, f (Fin.append x w) = false

variable {f g : BooleanFunction (n+b)}

theorem WitnessMatch.samples (h : WitnessMatch n b f g D) : SampleAgreement f g D := by
  intro ℓ hl xs
  obtain ⟨e,hi,_,he⟩ := h ℓ hl xs
  exact ⟨e,hi,he⟩

theorem WitnessMatch.indexed (h : WitnessMatch n b f g D) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ D) (xs : ι → BitString (n+b)) :
    ∃ e : Equiv.Perm (BitString (n+b)), Function.Involutive e ∧
      (∀ a, back n b (e a) = back n b a) ∧
      ∀ a i, f (shift a (xs i)) = g (shift (e a) (xs i)) := by
  let u := Fintype.equivFin ι
  obtain ⟨e,hi,hb,he⟩ := h _ hι (xs ∘ u.symm)
  exact ⟨e,hi,hb,fun a i => by simpa using he a (u i)⟩

/-- The translation with all witness offsets zero. -/
def liftInput (b : ℕ) (a : BitString n) : BitString (n+b) :=
  Fin.append a (fun _ => false)

theorem liftInput_shift (a x : BitString n) (w : BitString b) :
    shift (liftInput b a) (Fin.append x w) = Fin.append (shift a x) w := by
  funext i
  cases i using Fin.addCases <;> simp [shift,liftInput,Fin.append_left,Fin.append_right]

theorem restrict_translation (e : Equiv.Perm (BitString (n+b))) (hi : Function.Involutive e)
    (hb : ∀ a, back n b (e a) = back n b a) :
    ∃ u : Equiv.Perm (BitString n), Function.Involutive u ∧
      ∀ a, e (liftInput b a) = liftInput b (u a) := by
  let v (a : BitString n) := front n b (e (liftInput b a))
  have hv (a : BitString n) : e (liftInput b a) = liftInput b (v a) := by
    have hh := append_front_back (n := n) (b := b) (e (liftInput b a))
    rw [hb, liftInput, back_append] at hh
    exact hh.symm
  have hinv : Function.Involutive v := by
    intro a
    change front n b (e (liftInput b (v a))) = _
    rw [← hv,hi,liftInput,front_append]
  exact ⟨hinv.toPerm _,hinv,hv⟩

/-- A single permutation matches the entire vector of witness values
at each sampled input. The same permutation works for every threshold. -/
theorem WitnessMatch.vectors (h : WitnessMatch n b f g D)
    {S : Finset (BitString b)} (hf : Supported n S f) (hg : Supported n S g)
    (hk : S.card * k ≤ D) (hl : ℓ ≤ k) (xs : Fin ℓ → BitString n) :
    ∃ u : Equiv.Perm (BitString n), Function.Involutive u ∧
      ∀ a i (w : BitString b),
        f (Fin.append (shift a (xs i)) w) = g (Fin.append (shift (u a) (xs i)) w) := by
  let ys (p : ↥S × Fin ℓ) := Fin.append (xs p.2) p.1.val
  have hcard : Fintype.card (↥S × Fin ℓ) ≤ D := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hl).trans hk
  obtain ⟨e,hi,hb,he⟩ := h.indexed hcard ys
  obtain ⟨u,hu,heq⟩ := restrict_translation e hi hb
  refine ⟨u,hu,fun a i w => ?_⟩
  by_cases hw : w ∈ S
  · have hh := he (liftInput b a) (⟨w,hw⟩,i)
    simpa only [ys,heq,liftInput_shift] using hh
  · rw [hf _ _ hw,hg _ _ hw]

theorem WitnessMatch.decision (h : WitnessMatch n b f g D)
    {S : Finset (BitString b)} (hf : Supported n S f) (hg : Supported n S g)
    (hk : S.card * k ≤ D) (t : ℕ) :
    SampleAgreement (decision n b t f) (decision n b t g) k := by
  intro ℓ hl xs
  obtain ⟨u,hu,he⟩ := h.vectors hf hg hk hl xs
  refine ⟨u,hu,fun a i => ?_⟩
  exact congrArg (fun v : BooleanFunction b => decide (t ≤ #{w | v w = true}))
    (funext (he a i))

end QGCT.Masking
