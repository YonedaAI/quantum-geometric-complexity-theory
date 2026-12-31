module

public import QGCT.Consistency.Internal

/-!
# A fixed positive gain over two in the unrestricted gate count

Both the unrestricted joint variation and the surviving
two-parity tests occur within one fixed tag class. This gives
a lower bound on an arbitrary gate circuit even if its values
on every other class are entirely unconstrained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


open Function

variable {tag : BitString r}

theorem slice_eq (f : Word → Bool) (n : ℕ) :
    (Master.language f).slice n = slice f n := by
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [Language.slice,decide_eq_true_eq]
  rfl

theorem all_four {g : BooleanFunction n} (hl : l ≠ h) (hx : Exposes g l h) : Free g l h := by
  obtain ⟨w,e,he⟩ := hx
  intro a b
  let y (a b : Bool) := update (update w l a) h b
  have hi (a b) : y a b l = a := by simp [y,hl]
  have hj (a b) : y a b h = b := by simp [y]
  refine ⟨y a b,⟨y (!a) b,⟨?_,?_⟩,?_⟩,⟨y a (!b),⟨?_,?_⟩,?_⟩,hi _ _,hj _ _⟩
  · simp [hi]
  · intro k hk
    by_cases hh : k = h
    · simp [hh,hj]
    simp [y,hk,hh]
  · unfold y
    rw [he,he]
    cases a <;> cases b <;> cases e <;> decide
  · simp [hj]
  · intro k hk
    simp [y,hk]
  · unfold y
    rw [he,he]
    cases a <;> cases b <;> cases e <;> decide

theorem rich (h : Decodes f n e (Locks.code tag)) :
    Rich (slice f n) (region n (extent r)) := by
  intro i hi j hj hn
  obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
  obtain ⟨hc,hd⟩ := (mem_filter.mp hj).2
  rw [←slice_eq]
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact all_four hn (position (internal h ha hl hd))
  exact (all_four hn.symm (position (internal h hc hl hb))).swap

theorem ratio (h : Decodes f n e (Locks.code tag)) (hl : extent r+156 ≤ n) :
    1295*(n-extent r-154)+3 ≤ 647*(Centered.excess (Master.language f) n + 2) := by
  have hs : 2 ≤ (region n (extent r)).card := by rw [width]; omega
  have := improved (rich h) (retains h) hs
  rw [width] at this
  rw [Centered.excess_eq,slice_eq]
  exact this

def floor (n : ℕ) := 2*n+n/647-310

theorem fixed_tag (h : Decodes f n e (Locks.code tag)) :
    floor (n-extent r) ≤ Centered.excess (Master.language f) n := by
  unfold floor
  by_cases hn : extent r + 156 ≤ n
  · have := ratio h hn
    omega
  omega

theorem sat_floor (n : ℕ) : floor n ≤ Centered.excess Prefix.sat.language n := by
  let f (w : Word) := decide (w ∈ Prefix.sat.language)
  have he : Master.language f = Prefix.sat.language := Set.ext fun x => by
    change f x = true ↔ x ∈ Prefix.sat.language
    simp [f]
  let tag : BitString 0 := fun _ => false
  have h : Decodes f n false (Locks.code tag) := by
    intro x _
    simp [f]
  have hu := fixed_tag h
  simpa [extent,he] using hu

theorem sat_gates (n : ℕ) :
    2*n+n/647-310 ≤ complexity interpretation (single (Prefix.sat.language.slice n)) := by
  rw [←Centered.excess_eq]
  exact sat_floor n

end QGCT.Consistency.Fragment
