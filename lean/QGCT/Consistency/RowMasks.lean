module

public import QGCT.Consistency.CheckRows

/-!
# Relating finite row sets to positions in an actual raw word

The two marked variables lie at window offsets 12 and 12+d.
Every other prescribed site either lies inside the chosen word
or satisfies the necessary boundary conditions for the adjoining
neutral intervals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


abbrev Row := ℕ × String

def mask (f : Row → Bool) : List Row → ℕ
  | [] => 0
  | a::t => Nat.bit (f a) (mask f t)

theorem bit_mask (g : Row → Bool) (xs : List Row) (i : ℕ) :
    (mask g xs).testBit i = true ↔ ∃ y, xs[i]? = some y ∧ g y = true := by
  induction xs generalizing i with
  | nil => simp [mask]
  | cons a t ih =>
    cases i with
    | zero => simp [mask]
    | succ i => simp [mask,Nat.testBit_bit_succ,ih]

def Permits (d i : ℕ) (x : Word) (k : ℕ) (v : Bool) :=
  k = 12 ∨ k = 12+d ∨
  ((k+i+1 = 12 → v = false) ∧ (k+i+3 = 12 → v = true) ∧
    (k+i = 12+x.length → v = true) ∧
    (12 ≤ k+i → k+i < 12+x.length → x[k+i-12]? = some v))

instance : Decidable (Permits d i x k b) := by unfold Permits; infer_instance

def column (d : ℕ) (xs : List Row) (k : ℕ) : Column :=
  let f (b : Bool) := mask (fun y => decide (Permits d y.1 (letters y.2) k b)) xs
  (f false,f true)

def columns (d : ℕ) (xs : List Row) : List Column :=
  (List.range (d+24)).map (column d xs)

def Covered (d : ℕ) (e : Bool) (xs : List Row) :=
  xs.all (fun y => decide (Fit d e y.1 (letters y.2))) = true ∧
    (d ≠ 0 → ∀ a : Bool, xs.any (fun y => decide (bit (letters y.2) y.1 = a)) = true) ∧
    checkRows (columns d xs).length (columns d xs) (mask (fun _ => true) xs) = true

instance {xs : List Row} : Decidable (Covered d e xs) := by
  unfold Covered
  infer_instance

def Ready (d : ℕ) (e : Bool) :=
  (∀ R : Pattern, ∀ p : ℕ, ∃ i x, Fit d e i x ∧
    ∀ k < d+24, p+k ∈ R.sites → Permits d i x k (R.want (p+k))) ∧
  (d ≠ 0 → ∀ a : Bool, ∃ i x, Fit d e i x ∧ bit x i = a)

theorem Covered.ready {xs : List Row} (h : Covered d e xs) :
    Ready d e := by
  obtain ⟨hv,hb,hh⟩ := h
  constructor
  · intro R p
    obtain ⟨i,hi,ht⟩ := checkRows_sound R p (columns d xs) le_rfl hh
    obtain ⟨y,hy,_⟩ := (bit_mask _ _ _).mp hi
    refine ⟨y.1,letters y.2,of_decide_eq_true (List.all_eq_true.mp hv y
      (List.mem_of_getElem? hy)),?_⟩
    intro k hk hm
    have hc : (columns d xs)[k]? = some (column d xs k) := by
      simp [columns,hk]
    have hu := ht k _ hc hm
    have he : select (column d xs k) (R.want (p+k)) =
        mask (fun y => decide (Permits d y.1 (letters y.2) k (R.want (p+k)))) xs := by
      cases R.want (p+k) <;> rfl
    rw [he,bit_mask] at hu
    obtain ⟨z,hz,hg⟩ := hu
    have h₀ := Option.some.inj (hz.symm.trans hy)
    subst z
    exact of_decide_eq_true hg
  intro hd a
  obtain ⟨y,hy,hh⟩ := List.any_eq_true.mp (hb hd a)
  exact ⟨y.1,letters y.2,of_decide_eq_true (List.all_eq_true.mp hv y hy),of_decide_eq_true hh⟩

end QGCT.Consistency.LocalBits
