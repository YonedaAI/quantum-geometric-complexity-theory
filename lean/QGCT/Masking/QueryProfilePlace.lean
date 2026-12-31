module

public import QGCT.Masking.QueryProfileSingle

/-!
# One finite-field place at every cost scale

A place can be inert for this local sign coefficient even if it is
observed exhaustively. In the active case the precision and the
order-times-bits conditions are independent.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

def window (D : ℕ → ℕ) (c : ℕ) (P : Prop) : Schedule :=
  fun n d => {j | d ≤ D n ∧ P ∧ j = c}

theorem window_read (D : ℕ → ℕ) (c : ℕ) (P : Prop) (b : ℝ) :
    Cycles.Normalized (Magnitude.interval D (fun _ => P)) c b = Mixed.Reads (window D c P) b := by
  funext n f g
  apply propext
  constructor
  · rintro h d _ ⟨hd,hp,rfl⟩
    exact h d ⟨hd,hp⟩
  exact fun h d hd => h d c ⟨hd.1,hd.2,rfl⟩

theorem entry_tradeoff (P : Prop) (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b) (hc : 0 < c)
    (hd : PolynomiallyBounded D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    Classification α A r (Cycles.Normalized (Magnitude.interval D (fun _ => P)) c b)
      (2 ≤ b ∧ (P ∧ rate α c ≤ b^2) ∧ Coverage A D) := by
  rw [window_read]
  have hw : Free.Window (window D c P) := by
    refine ⟨fun n => D n+c,by fun_prop,Eventually.of_forall ?_⟩
    rintro n d _ ⟨hu,_,rfl⟩ _
    exact ⟨hu.trans (Nat.le_add_right ..),Nat.le_add_left ..⟩
  apply single ha hl hb hw (half_entries hb) _ hA he r
  intro hp
  have ht : Mixed.high_capped (window D c P) (adjust α b) :=
    ⟨D,hd,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
  have hu : Mixed.admitted (window D c P) (adjust α b) =
      Magnitude.interval D (fun _ => P ∧ rate α c ≤ b^2) := by
    ext n d
    constructor
    · rintro ⟨_,⟨hd,hp,rfl⟩,_,hh⟩
      exact ⟨hd,hp,(admitted_iff ha hb.le).mp hh⟩
    exact fun h => ⟨c,⟨h.1,h.2.1,rfl⟩,hc,(admitted_iff ha hb.le).mpr h.2.2⟩
  rw [← hu]
  exact Profile.entries ha hl hp ht

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

theorem place_tradeoff {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (P : Place K)
    (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hd : PolynomiallyBounded D) (hA : Base A) (he : BelowFull A) (r : ℕ) :
    let c := Nat.gcd H.index (degree P)
    Classification α A r (Cycles.measured h s t P D b)
      (2 ≤ b ∧ (Odd (degree P/c) ∧ rate α c ≤ b^2) ∧ Coverage A D) := by
  rw [Cycles.measured_eq h s t P D hb]
  exact entry_tradeoff _ ha hl hb (Nat.gcd_pos_of_pos_right _ (degree_pos P)) hd hA he r

end Coherent.Quotients.Fusion

end QGCT.Masking
