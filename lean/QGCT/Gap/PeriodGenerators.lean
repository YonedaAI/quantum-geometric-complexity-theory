module

public import QGCT.Gap.PeriodControl

/-!
# Bounded generators and one exceptional remainder

Each exactness spectrum is generated in a window of length
(8m+1) times the determinant radius. A single common set of
smaller generators suffices away from one bounded remainder.
The same description works on each sublevel of either loss.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum

variable {f : ℕ → ℝ} {H : ℕ}

def piece (F : Family n) (d : ℕ) :=
  0 < d ∧ d ≤ radius F.card ∧ defect (outputs F) d = 0

def generated (P : ℕ → Prop) (T N : ℕ) :=
  ∃ L : List ℕ, L.sum = N ∧ ∀ d ∈ L, d ≤ T ∧ P d

theorem radius_le (m H : ℕ) : radius m ≤ cutoff m H := by
  unfold cutoff
  rw [Nat.add_mul,one_mul]
  omega

theorem first_window (m : ℕ) : cutoff m 0 = (8*m+1)*radius m := by simp [cutoff]

namespace Controlled

variable (h : Controlled F f)
include h

theorem induction {P : ℕ → Prop}
    (base : ∀ n, n ≤ cutoff F.card H → f n ≤ H → P n)
    (step : ∀ d r, piece F d → f (d+r) = f r → P r → P (d+r))
    (hN : f N ≤ H) : P N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases ht : N ≤ cutoff F.card H
    · exact base _ ht hN
    obtain ⟨d,hd,hl,hn,hz,he⟩ := h.step N H hN (lt_of_not_ge ht)
    have hp := ih (N-d) (by omega) (he.trans_le hN)
    have ha : d+(N-d) = N := Nat.add_sub_of_le hn.le
    exact ha ▸ step d (N-d) ⟨hd,hl,hz⟩ (by rw [ha,he]) hp

theorem normal (hN : f N ≤ H) :
    ∃ r ≤ cutoff F.card H, ∃ L : List ℕ, L.sum + r = N ∧
      (∀ d ∈ L, piece F d) ∧ f r = f N := by
  apply h.induction (P:=fun N => ∃ r ≤ cutoff F.card H, ∃ L : List ℕ, L.sum + r = N ∧
    (∀ d ∈ L, piece F d) ∧ f r = f N) _ _ hN
  · exact fun n hn _ => ⟨n,hn,[],by simp⟩
  rintro d s hd he ⟨r,hr,L,hl,hp,hf⟩
  exact ⟨r,hr,d::L,by rw [List.sum_cons,add_assoc,hl],by simp [hd]; exact hp,hf.trans he.symm⟩

theorem at_most {x : ℝ} (hx : x ≤ H) :
    f N ≤ x ↔ ∃ r ≤ cutoff F.card H, ∃ L : List ℕ, L.sum + r = N ∧
      (∀ d ∈ L, piece F d) ∧ f r ≤ x := by
  constructor
  · intro hn
    obtain ⟨r,hr,L,hl,hp,hf⟩ := h.normal (hn.trans hx)
    exact ⟨r,hr,L,hl,hp,hf.trans_le hn⟩
  rintro ⟨r,_,L,rfl,hp,hf⟩
  induction L with
  | nil => simpa
  | cons d L ih =>
    have hz := h.common d (hp d (by simp)).2.2
    rw [List.sum_cons,add_assoc]
    simpa only [hz,zero_add] using (h.sub d (L.sum+r)).trans
      (add_le_add le_rfl (ih fun i hi => hp i (List.mem_cons_of_mem _ hi)))

theorem generators :
    f N = 0 ↔ generated (fun d => f d = 0) ((8*F.card+1)*radius F.card) N := by
  rw [← first_window]
  constructor
  · intro hn
    obtain ⟨r,hr,L,hl,hp,hf⟩ := h.normal (H:=0) (by rw [hn,Nat.cast_zero] : f N ≤ (0:ℕ))
    refine ⟨r::L,by rw [List.sum_cons,add_comm,hl],?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact ⟨hr,hf.trans hn⟩
    exact ⟨(hp d hd).2.1.trans (radius_le _ _),h.common d (hp d hd).2.2⟩
  rintro ⟨L,rfl,hL⟩
  induction L with
  | nil => exact h.zero
  | cons d L ih =>
    have he := ih fun i hi => hL i (List.mem_cons_of_mem _ hi)
    have hz := (hL d (by simp)).2
    rw [List.sum_cons]
    exact le_antisymm ((h.sub d L.sum).trans_eq (by rw [he,hz,add_zero])) (h.nonneg _)


theorem compare {g : ℕ → ℝ} (gs : ∀ a b, g (a+b) ≤ g a + g b)
    (hh : ∀ N, f N ≤ H) :
    (∀ N, g N ≤ f N) ↔ ∀ N ≤ cutoff F.card H, g N ≤ f N := by
  refine ⟨fun h N _ => h N,fun h₀ N => ?_⟩
  apply h.induction (P:=fun i => g i ≤ f i) (fun i hi _ => h₀ i hi) _ (hh N)
  intro d r hd he hr
  have hg := h₀ d (hd.2.1.trans (radius_le _ _))
  rw [h.common d hd.2.2] at hg
  rw [he]
  exact (gs _ _).trans ((add_le_add hg hr).trans_eq (zero_add _))

end Controlled

def window (m : ℕ) := (8*m+1)*radius m

theorem batch_generators (F : Family n) (R N : ℕ) :
    ExactAt (outputs F) R N ↔ generated (ExactAt (outputs F) R) (window F.card) N := by
  simpa only [excess_zero F R,window] using (excess_control F).generators (N:=N)

theorem price_generators (F : Family n) (N : ℕ) :
    Budgets (outputs F) N ↔ generated (Budgets (outputs F)) (window F.card) N := by
  simpa only [shortfall_zero,window] using (shortfall_control F).generators (N:=N)

theorem common_generators (F : Family n) (R N : ℕ) :
    (ExactAt (outputs F) R N ∧ Budgets (outputs F) N) ↔
      generated (fun d => ExactAt (outputs F) R d ∧ Budgets (outputs F) d)
        (window F.card) N := by
  simpa only [Nat.cast_eq_zero,defect_exact F _ R,window] using
    (defect_control F).generators (N:=N)


end QGCT.Gap.Cover.Determinants
