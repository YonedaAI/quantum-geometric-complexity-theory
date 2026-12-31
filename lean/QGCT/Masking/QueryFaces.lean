module

public import QGCT.Masking.QueryGradient

/-!
# A coordinate face in every orientation controls the whole cube

For any prescribed q free coordinates, suppose some fixing of all
remaining coordinates gives a full face on which a quantum test has
acceptance at most ε. Then the test has a quantitative global bound
if it uses at most q calls. No density hypothesis is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n t : ℕ} {p : BooleanFunction n → ℂ}
  {C : BooleanFunction n → Prop} {ε : ℝ}

def Faces (C : BooleanFunction n → Prop) (t : ℕ) : Prop :=
  ∀ S : Finset (BitString n), #S ≤ t → ∃ g : BooleanFunction n, ∀ f : BooleanFunction n, (∀ x ∉ S, f x = g x) → C f

theorem Faces.nonempty (h : Faces C t) : ∃ g, C g := by
  obtain ⟨g,hg⟩ := h ∅ (by simp)
  exact ⟨g,hg g (by simp)⟩

theorem Faces.paired (h : Faces C (t+1)) (x : BitString n) :
    Faces (fun g => C g ∧ C (toggle x g)) t := by
  intro S hs
  obtain ⟨g,hg⟩ := h (insert x S) ((card_insert_le ..).trans (Nat.succ_le_succ hs))
  refine ⟨g,fun f hf => ⟨hg f ?_,hg _ ?_⟩⟩
  · intro a ha
    exact hf a (fun hh => ha (mem_insert_of_mem hh))
  intro a ha
  have hn := not_or.mp (mt mem_insert.mpr ha)
  simp [toggle,flipSet,hn.1,hf a hn.2]

theorem Faces.small {D : Finset (BooleanFunction n)} (hc : 2^t * #D < 2^(2^n)) :
    Faces (fun f => f ∉ D) t := by
  classical
  intro S hs
  let U := (S.powerset ×ˢ D).image fun p => flipSet p.2 p.1
  have hu : #U < 2^(2^n) := by
    apply card_image_le.trans_lt
    rw [card_product,card_powerset]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)).trans_lt hc
  obtain ⟨g,hg⟩ : ∃ g, g ∉ U := by
    by_contra! h
    have he : U = univ := eq_univ_of_forall h
    simp [he,BooleanFunction,BitString] at hu
  refine ⟨g,fun f hf hD => hg (mem_image.mpr ⟨(differenceSet f g,f),
    mem_product.mpr ⟨mem_powerset.mpr ?_,hD⟩,?_⟩)⟩
  · intro x hx
    exact Classical.byContradiction fun hn => (mem_filter.mp hx).2 (hf x hn).symm
  change flipSet f (differenceSet f g) = g
  funext x
  simp only [flipSet,differenceSet,mem_filter,mem_univ,true_and]
  cases g x <;> cases f x <;> decide

theorem Expansion.face_bound (hp : Expansion t p) (hc : Faces C t)
    (hε : 0 ≤ ε) (h : ∀ f, C f → |(p f).re| ≤ ε) (g : BooleanFunction n) :
    |(p g).re| ≤ (2 * 2^n + 1 : ℝ)^t * ε := by
  induction t generalizing p C ε g with
  | zero =>
    obtain ⟨f,hf⟩ := hc.nonempty
    rw [hp.constant g f,pow_zero,one_mul]
    exact h f hf
  | succ t ih =>
    obtain ⟨f,hf⟩ := hc.nonempty
    have hd (x : BitString n) (u : BooleanFunction n) :
        |(Coherent.derivative p x u).re| ≤ (2 * 2^n + 1 : ℝ)^t * (2 * ε) := by
      apply ih (hp.derivative x) (hc.paired x) (by positivity)
      intro v hv
      rw [derivative_abs,two_mul]
      exact (abs_sub ..).trans (add_le_add (h _ hv.2) (h v hv.1))
    have hl := derivative_global (by positivity) hd g f
    have hm : (1:ℝ) ≤ (2 * 2^n + 1 : ℝ)^t := one_le_pow₀ (by simp)
    rw [pow_succ]
    linarith only [hl,h f hf,mul_le_mul_of_nonneg_right hm hε]

theorem Experiment.face_bound (E : Experiment n t) (hc : Faces C t)
    (hε : 0 ≤ ε) (h : ∀ f, C f → E.accept f ≤ ε) (g : BooleanFunction n) :
    E.accept g ≤ (2 * 2^n + 1 : ℝ)^(2*t) * ε := by
  have hg : 0 ≤ E.accept g := (E.effect _).1
  have hh : E.accept g ≤ (2 * 2^n + 1 : ℝ)^t * (Real.sqrt (E.accept g) * Real.sqrt ε) := by
    apply (le_abs_self (E.pairing g g).re).trans
    apply (E.expansion_pairing g).face_bound hc (by positivity)
    intro f hf
    exact (effect_pair E.symm E.effect (E.output g) (E.output f)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h f hf)) (Real.sqrt_nonneg _))
  rcases hg.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ hp
  have hu := pow_le_pow_left₀ hg hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hg,Real.sq_sqrt hε,← pow_mul] at hu
  exact (show E.accept g * E.accept g = E.accept g ^ 2 by ring).le.trans
    (hu.trans_eq (by rw [mul_comm t 2]; ring))

end Coherent

end QGCT.Masking
