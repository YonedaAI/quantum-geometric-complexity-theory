module

public import QGCT.Masking.QueryProjectiveBlind

/-!
# Separating the structural and cost roles of a measurement

A precise channel may certify the common quotient while carrying no
usable cost orders. A second channel can then be used at the coarser
precision of that quotient. Certification may use an arbitrary
positive power.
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

def Certifies (α : ℝ) (C : Magnitude.Tests) :=
  ∀ r, ∀ᶠ n in atTop, ∀ f g, Tree (width α n) r g → C n f g →
    Shared (width α n) (r+1) f g

structure Conditional (α : ℝ) (U : ℕ → Set ℕ) (M : Magnitude.Tests) : Prop where
  transfer : ∀ C, Certifies α C → Transfer α U (pair C M)
  lower : Lower α U M

theorem Profile.conditional (h : Profile α U M) : Conditional α U M :=
  ⟨fun _ _ => h.transfer.weaken (fun _ => Set.Subset.rfl) (fun _ _ _ hh => hh.2),h.lower⟩

theorem Conditional.attach (h : Conditional α U M) (hc : Profile α V C)
    (he : Certifies α C) : Profile α (Joint.union V U) (pair C M) :=
  ⟨(hc.transfer.weaken (N := pair C M) (V := V) (fun _ => Set.Subset.rfl)
    (fun _ _ _ hh => hh.1)).union (h.transfer C he),hc.lower.combine h.lower⟩

theorem Conditional.union (h : Conditional α U M) (k : Conditional α V N) :
    Conditional α (Joint.union U V) (pair M N) := by
  refine ⟨fun C hc => ?_,h.lower.combine k.lower⟩
  exact ((h.transfer C hc).weaken (N := pair C (pair M N)) (V := U)
    (fun _ => Set.Subset.rfl) (fun _ _ _ hh => ⟨hh.1,hh.2.1⟩)).union
    ((k.transfer C hc).weaken (fun _ => Set.Subset.rfl) (fun _ _ _ hh => ⟨hh.1,hh.2.2⟩))

theorem Certifies.weaken (h : Certifies α C) (he : ∀ n f g, E n f g → C n f g) :
    Certifies α E :=
  fun r => (h r).mono fun n hn f g hg h => hn f g hg (he n f g h)

def Signal (W : Schedule) :=
  ∀ k, ∀ᶠ n in atTop, ∃ t ≥ k, ∃ c, c+1 ∈ W n (2*t)

theorem certifies (α : ℝ) (hs : Mixed.Sees W b C) (hb : 2 ≤ b)
    (hw : Signal W) : Certifies α C := by
  intro r
  filter_upwards [hs,allowed hb,hw (2^r)] with n hn hh ht
  intro f g hg hm
  obtain ⟨t,ht,c,hc⟩ := ht
  have hu : Near f g (c+1) (2*t) (error b n) := by
    rw [near_iff]
    have hv : error b n * (2^n)^(c+1) = 2*(2^(c+1)/b)^n := by
      rw [error,div_pow,Dense.swapped (2:ℝ) n (c+1),one_div,mul_assoc,inv_mul_eq_div]
    rw [hv]
    exact hn f g hm _ _ hc
  exact hu.shared ht hh hg

theorem reads_sees (W : Schedule) (b : ℝ) :
    Mixed.Sees W b (Mixed.Reads W b) :=
  Eventually.of_forall fun _ _ _ h d c hc =>
    Cycles.Close.double (fun xs => (Cycles.normalize ..).mp (h d c hc xs))

theorem sparse_certifies (α : ℝ) (Q : ℕ → ℕ) (hb : 2 ≤ b) (hw : Signal W) :
    Certifies α (Joint.sparse W Q b) := by
  intro r
  filter_upwards [allowed hb,hw (2^r)] with n hn ht
  intro f g hg hm
  obtain ⟨t,ht,c,hc⟩ := ht
  exact ((observed (hm _ _ hc)).close _ le_rfl).shared ht hn hg

end Coherent.Quotients.Fusion

end QGCT.Masking
