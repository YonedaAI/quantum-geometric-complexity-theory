module

public import QGCT.Masking.QueryThreshold

/-!
# Finite transfer after coherent repetition

A direct measurement suffices for small errors. With extra queries,
the allowed raw error grows quadratically in the number of rotations,
up to but excluding the trivial tolerance one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent

variable {n m t l T B s q : ℕ} {f g : BooleanFunction n}
    {H : BooleanFunction n → Prop} {ε : ℝ}

theorem Certifies.rejects {E : Experiment n t} (h : Certifies B f H E)
    (hE : Ready E) (hg : H g) (hT : 128*l*t ≤ T)
    (he : ε < 1) (hl : 8*ε*2^n < (l:ℝ)^2*(B:ℝ)^2) : ¬ Close f g T ε := by
  intro hc
  have hh : 2 * E.accept g ≤ E.accept f := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
    linarith only [h.2.1,h.2.2 g hg]
  have hu := hE.lower hh hT he hc
  linarith only [hl,mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg (l:ℝ)),
    mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2^n)]

def Margin (n T B : ℕ) (ε : ℝ) : Prop :=
  0 < B ∧ ∃ t, Resolves n B t ∧
    ((T = t ∧ 2*ε*2^n ≤ (B:ℝ)^2) ∨
      ∃ l, 128*l*t ≤ T ∧ ε < 1 ∧ 8*ε*2^n < (l:ℝ)^2*(B:ℝ)^2)

theorem Margin.reconstruct [Fintype {g // H g}] (hm : Margin n T B ε)
    (hh : Close f g T ε) (hc : Fintype.card {g // H g} ≤ 2^q)
    (hH : Amplifier.Valid H) (hg : H g) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  obtain ⟨hB,t,hr,hT⟩ := hm
  rcases Amplifier.alternative hc hH hB hr f with h|hw
  · exact h
  obtain ⟨E,hE,he⟩ := hw.prepares hr.pos (by unfold tests Game.samples; positivity) hB
  exfalso
  rcases hT with ⟨rfl,hd⟩|⟨l,hk,hd,hl⟩
  · exact he.excludes hg hd hh
  exact he.rejects hE hg hk hd hl hh

theorem Margin.size (hm : Margin n T B ε) (hh : Close f g T ε)
    (hs : 6*(n+1) ≤ s) (hg : Moments.size g ≤ s) :
    Moments.size f ≤ reconstruction n B s := by
  obtain ⟨v,rfl⟩ := hm.reconstruct hh (small_card n s) (Amplifier.character_small hs) hg
  exact ensemble_bound v

theorem Margin.price (hm : Margin n T B ε) (hh : Close f g T ε)
    (hs : 6*(n+1) ≤ s) (hg : batchSize g ≤ s) :
    batchSize f ≤ reconstruction n B s := by
  obtain ⟨v,rfl⟩ := hm.reconstruct (H := Cheap s) hh (class_card n s)
    (Amplifier.character_cheap hs) (Nat.ceil_le.mp hg)
  exact Nat.ceil_le.mpr (batch_ensemble v)

end Coherent

end QGCT.Masking
