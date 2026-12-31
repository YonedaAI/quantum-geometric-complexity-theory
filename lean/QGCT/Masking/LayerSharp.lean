module

public import QGCT.Masking.LayerAddress
public import QGCT.Masking.LayerCriterion

/-!
# The exact finite order for identifying a Boolean degree layer

Against degree at most r, complete translated samples force the top
layer precisely when d ≥ 2^r or d+r > n. For positive r a single
even tensor has exactly the same threshold. The lower witnesses both
have degree at most r and match every sampled output by one involution.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Rigidity

namespace Layers

variable {n d r k : ℕ} {f g : BooleanFunction n}

def Determines (r : ℕ) (P : BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∀ f g, Low (r+1) g → P f g → Low r (combine f g)

def Cutoff (n d r : ℕ) := 2^r ≤ d ∨ n < d+r

theorem high (h : Agreement f g d) (hg : Low (r+1) g) (hd : 2^r ≤ d) :
    Low r (combine f g) := by
  have he : EntryClose f g (2^r*1) 0 := by
    intro m hm xs
    simp [h m (by omega) xs]
  exact he.low hg (d := 1) (by exact Nat.one_le_pow _ _ (by decide))
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (multiplicity_pos _).ne'))
    (by positivity)

theorem sharp {P : BooleanFunction n → BooleanFunction n → Prop}
    (hl : ∀ f g, Low (r+1) f → Low (r+1) g → SampleAgreement f g d → P f g)
    (hu : ∀ f g, Low (r+1) g → P f g → Agreement f g d) :
    Determines r P ↔ Cutoff n d r := by
  constructor
  · intro h
    by_contra hn
    unfold Cutoff at hn
    push Not at hn
    obtain ⟨f,g,hf,hg,hs,he⟩ := sparse_pair hn.1 hn.2
    exact he (h f g hg (hl _ _ hf hg hs))
  intro h f g hg he
  have ha := hu f g hg he
  exact h.elim (high ha hg) (ha.low hg)

theorem agreement_iff (n d r : ℕ) :
    Determines (n := n) r (fun f g => Agreement f g d) ↔ Cutoff n d r :=
  sharp (fun _ _ _ _ h => h.agreement) (fun _ _ _ h => h)

theorem sample_iff (n d r : ℕ) :
    Determines (n := n) r (fun f g => SampleAgreement f g d) ↔ Cutoff n d r :=
  sharp (fun _ _ _ _ h => h) (fun _ _ _ h => h.agreement)

theorem both_iff (n d r : ℕ) :
    Determines (n := n) r (fun f g => Low (r+1) f ∧ SampleAgreement f g d) ↔ Cutoff n d r :=
  sharp (fun _ _ hf _ h => ⟨hf,h⟩) (fun _ _ _ h => h.2.agreement)

theorem push_shift (v x : BitString n) :
    push false (shift v x) = shift (push false v) (push false x) := by
  funext i
  cases i using Fin.cases <;> simp [push,shift]

theorem unbalance (h : Low r (combine (balance f) (balance g))) :
    Low r (combine f g) := by
  have hh := h.pullback (push false) push_shift
  have he : combine (balance f) (balance g) ∘ push false = combine f g := by
    funext x
    simp [balance,combine]
  rwa [he] at hh

theorem even_iff (n k : ℕ) (hr : 0 < r) :
    Determines (n := n) r (fun f g => EvenAgreement f g k) ↔ Cutoff n (2*k) r := by
  constructor
  · intro h
    exact (agreement_iff _ _ _).mp fun f g hg ha => h f g hg (ha _ le_rfl)
  intro h f g hg he
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply unbalance
  apply (agreement_iff (n+1) (2*k+1) (s+1)).mpr _ _ _ hg.balance (balance_agree he)
  unfold Cutoff at *
  omega

theorem even_residual (h : EvenAgreement f g k) (hr : n < 2*k+r) :
    ∃ a : BitString n, ∃ b : Bool, Low r (fun x => f x ^^ (g (shift a x) ^^ b)) := by
  obtain ⟨u,hu⟩ := (balance_agree h).low_residual (r := r) (by omega)
  refine ⟨rest u,u 0,?_⟩
  have hh := hu.pullback (push false) push_shift
  have he : combine (balance f) (translates (balance g) u) ∘ push false =
      fun x => f x ^^ (g (shift (rest u) x) ^^ u 0) := by
    funext x
    simp only [Function.comp_apply,combine,translates,balance,rest_shift,rest_push,push_zero]
    simp [shift,Bool.xor_comm]
  rwa [he] at hh

end Layers

end QGCT.Masking
