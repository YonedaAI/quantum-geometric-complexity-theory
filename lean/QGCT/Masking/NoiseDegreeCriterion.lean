module

public import QGCT.Masking.NoiseDegreeTransfer

/-!
# The exact order and precision criterion for every positive degree

Use degree bound R, actual measurement order D and raw tolerance ε·2^n.
Joint total variation and all lower sign entries suffice exactly when
the order eventually reaches 2^R and the raw tolerance divided by the
order is polynomially bounded. A single tensor also requires eventually
even order. Each criterion controls size, batch price, and unique
recovery of the degree R layer with polynomially many errors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {r R : ℕ} {T D : ℕ → ℕ} {e : ℕ → ℝ}

def Threshold (R : ℕ) (D : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 2^R ≤ D n) ∧ Precision D e

def TopRecovery (R : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, ∀ f g, Low (R+1) g → P n f g →
    ∃! u, Low R u ∧ edits f (combine g u) ≤ p n

def Transfer (R : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (cost : {n : ℕ} → BooleanFunction n → ℕ) : Prop :=
  ∀ F G : Tables, (∀ᶠ n in atTop, Low (R+1) (G n) ∧ P n (F n) (G n)) →
    PolynomiallyBounded (fun n => cost (F n))

def Classification (R : ℕ) (P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop)
    (A : Prop) : Prop :=
  (TopRecovery R P ↔ A) ∧ (Transfer R P size ↔ A) ∧ (Transfer R P batchSize ↔ A)

theorem Precision.mul (h : Precision D e) (c : ℕ) (hm : ∀ᶠ n in atTop, D n ≤ c * T n) :
    Precision T e := by
  obtain ⟨p,hp,hh⟩ := h
  refine ⟨fun n => c * p n,by fun_prop,?_⟩
  filter_upwards [hm,hh] with n hn he
  apply he.trans
  exact_mod_cast ((Nat.mul_le_mul_right (p n) hn).trans (show c*T n*p n ≤ T n*(c*p n)
    by exact le_of_eq (by ring)))

theorem half_threshold (r : ℕ) (D : ℕ → ℕ) (e : ℕ → ℝ) :
    DegreeScale r (fun n => D n/2) e ↔ Threshold (r+1) D e := by
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨h.mono fun n hn => by change 2^r ≤ D n/2 at hn;rw [pow_succ];omega,
      hp.mul 1 (Eventually.of_forall fun _ => by omega)⟩
  rintro ⟨h,hp⟩
  refine ⟨h.mono (fun n hn => by change 2^r ≤ D n/2;rw [pow_succ] at hn;omega),hp.mul 3 ?_⟩
  filter_upwards [h] with n hn
  rw [pow_succ] at hn
  have hh : 0 < 2^r := by positivity
  omega

theorem effective_threshold (r : ℕ) (D : ℕ → ℕ) (e : ℕ → ℝ) :
    DegreeScale r (fun n => effective (D n)) e ↔
      (∀ᶠ n in atTop, Even (D n)) ∧ Threshold (r+1) D e := by
  rw [← half_threshold]
  constructor
  · rintro ⟨h,hp⟩
    have hv : ∀ᶠ n in atTop, Even (D n) := by
      filter_upwards [h] with n hn
      by_contra ho
      simp [effective,ho] at hn
    exact ⟨hv,(h.and hv).mono (fun _ hn => by simpa [effective,hn.2] using hn.1),
      hp.mul 1 (hv.mono fun _ hn => by simp [effective,hn])⟩
  rintro ⟨hv,h,hp⟩
  exact ⟨(h.and hv).mono (fun _ hn => by simpa [effective,hn.2] using hn.1),
    hp.mul 1 (hv.mono fun _ hn => by simp [effective,hn])⟩

variable (hR : 0 < R) (D : ℕ → ℕ) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (ht : PolynomiallyBounded D ∨ Admissible e)
include hR he ht

theorem tv_classification :
    Classification R (fun n f g => TVClose f g (D n) (e n)) (Threshold R D e) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [← half_threshold]
  exact (Measures.tv D he).transfer_iff
    (ht.elim (fun h => Or.inr ⟨h.mono_of_le fun _ => Nat.div_le_self _ _,he⟩) Or.inl) r

theorem entry_classification :
    Classification R (fun n f g => EntryClose f g (D n) (e n)) (Threshold R D e) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [← half_threshold]
  exact (Measures.entries D he).transfer_iff
    (ht.elim (fun h => Or.inr ⟨h.mono_of_le fun _ => Nat.div_le_self _ _,he⟩) Or.inl) r

theorem single_classification :
    Classification R (fun n f g => SingleClose f g (D n) (e n))
      ((∀ᶠ n in atTop, Even (D n)) ∧ Threshold R D e) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  rw [← effective_threshold]
  have hh (n) : effective (D n) ≤ D n := by unfold effective;split <;> omega
  exact (Measures.single D he).transfer_iff
    (ht.elim (fun h => Or.inr ⟨h.mono_of_le hh,he⟩) Or.inl) r

end Noise

end QGCT.Masking
