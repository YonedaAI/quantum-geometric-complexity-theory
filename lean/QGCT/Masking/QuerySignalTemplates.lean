module

public import QGCT.Masking.QuerySignalWiring

/-!
# Templates with an explicit coordinate face for every hidden function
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

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

open Cslib.Circuits

variable (J : Template n j)

def seed (j : ℕ) [NeZero j] : Template (1*j+j) j where
  base := oddBit (wordBasis j) 0 1
  mask := fun _ => true
  read := back (1*j) j
  embed y := Fin.append (fun _ : Fin (1*j) => false) y
  read_wire i := .inr ⟨Fin.natAdd (1*j) i,fun _ => rfl⟩
  embed_wire i := by
    cases i using Fin.addCases with
    | left i => exact .inl (fun _ => Fin.append_left ..)
    | right i => exact .inr ⟨i,fun _ => Fin.append_right ..⟩
  section_id y := back_append (fun _ : Fin (1*j) => false) y
  active _ := rfl
  zero y := by
    have h := oddMasked_zero (wordBasis j) 0 1 (fun _ => false) y
    rw [oddMasked_false] at h
    exact h

theorem seed_write [NeZero j] (u : BooleanFunction j) :
    (seed j).write u = oddMasked (wordBasis j) 0 1 u := by
  funext x
  simp only [Template.write,seed,Bool.true_and]
  rfl

def detector (p : ℕ) (x : BitString (p+1)) := decide (rest x = origin p)

theorem detector_size (p : ℕ) : size (detector p) ≤ 2*p+1 :=
  (complexity_select (fun x => decide (x = origin p)) Fin.succ).trans
    (Boolean.synthesis_minterm id (origin p)).complexity_le

def Template.extend (p : ℕ) : Template (n+(p+1)) j where
  base := branch J.base J.base p
  mask x := J.mask (front n (p+1) x) && detector p (back n (p+1) x)
  read := J.read ∘ front n (p+1)
  embed y := Fin.append (J.embed y) (origin (p+1))
  read_wire i := by
    rcases J.read_wire i with hh|⟨k,hk⟩
    · exact .inl fun _ => hh _
    exact .inr ⟨Fin.castAdd (p+1) k,fun _ => hk _⟩
  embed_wire i := by
    cases i using Fin.addCases with
    | left i =>
      rcases J.embed_wire i with hh|⟨k,hk⟩
      · exact .inl fun _ => (Fin.append_left ..).trans (hh _)
      exact .inr ⟨k,fun _ => (Fin.append_left ..).trans (hk _)⟩
    | right i => exact .inl (fun _ => Fin.append_right ..)
  section_id y := by simp [J.section_id]
  active y := by simp [detector,J.active,show rest (origin (p+1)) = origin p from rfl]
  zero y := by simp [branch,J.zero,origin]

theorem Template.extend_write (p : ℕ) (u : BooleanFunction j) :
    (J.extend p).write u = branch (J.write u) J.base p := by
  funext x
  simp only [write,extend,branch,detector,Function.comp_apply]
  split
  · rename_i hh
    simp only [hh,decide_true,Bool.and_true]
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c && d)) =
      ((a ^^ (c && d)) ^^ b) by decide) _ _ _ _
  rename_i hh
  simp [hh]

def Template.balanced : Template (n+1) j where
  base := balance J.base
  mask := J.mask ∘ rest
  read := J.read ∘ rest
  embed y := push false (J.embed y)
  read_wire i := by
    rcases J.read_wire i with hh|⟨k,hk⟩
    · exact .inl fun _ => hh _
    exact .inr ⟨k.succ,fun _ => hk _⟩
  embed_wire i := by
    cases i using Fin.cases with
    | zero => exact .inl (fun _ => rfl)
    | succ i =>
      rcases J.embed_wire i with hh|⟨k,hk⟩
      · exact .inl fun _ => (Fin.cons_succ ..).trans (hh _)
      exact .inr ⟨k,fun _ => (Fin.cons_succ ..).trans (hk _)⟩
  section_id y := by simp [J.section_id]
  active y := by simp [J.active]
  zero y := by simp [balance,J.zero]

theorem Template.balanced_write (u : BooleanFunction j) :
    J.balanced.write u = balance (J.write u) := by
  funext x
  simp only [write,balanced,balance,Function.comp_apply,Bool.xor_assoc]

end Coherent.Quotients.Fusion

end QGCT.Masking
