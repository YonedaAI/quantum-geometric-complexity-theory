module

public import QGCT.Catalog.SATPathDiagonal

/-!
# An unrestricted nondeterministic bound for negative SAT certificates

Soundness rules out all accepting paths on the positive side. On
negative instances only one cheap accepting branch is needed. This
includes recognizers with no bound on rejecting computations.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

variable {L : Set (List Bool)} {t s : ℕ → ℕ}

def Supports (N : MultiTapeNTM k Bool Q) (L : Set (List Bool)) (m T S : ℕ) :=
  ∀ x : List Bool, x.length = m →
    (x ∈ L → Fast N x T S) ∧ (N.Accepts x → x ∈ L)

theorem support (H : N.DecidesInTimeAndSpace encBits L
    (fun x => t x.length) (fun x => s x.length)) (m : ℕ) :
    Supports N L m (t m) (s m) := by
  intro x hx
  subst m
  exact ⟨fun h => fast (H x).1 (H x).2.1 ((H x).2.2.mp h),(H x).2.2.mpr⟩

def negative (H : Supports N Lᶜ (span d p) T S) (h : Table L d p) :
    Diagonal N p T S (univ : Finset (Name d)) where
  runs i := ((H _ (sample_length p i.val i.val)).1
    (show sample p i.val i.val ∉ L by rw [h _ _]; simp)).record
  sound i j hij _ := Subtype.ext (by
    by_contra hn
    exact (H _ (sample_length p i.val j.val)).2 hij ((h i.val j.val).mpr hn))

theorem square [Finite Q] (H : Supports N Lᶜ m T S)
    (h : ∀ d p, span d p = m → Table L d p) :
    (m-219)^2 ≤ 32 * (costBits k Q T S * T) := by
  by_cases hm : 203 ≤ m
  · obtain ⟨d,p,he,_,hu⟩ := exact_length hm
    have ht := h d p he
    rw [← he] at H
    have hb := (negative H ht).square (h := d) (by simp [Name])
    exact (Nat.pow_le_pow_left (by omega : m-219 ≤ 16*(d-1)) _).trans hb
  rw [Nat.sub_eq_zero_of_le (by omega)]
  simp

theorem complement [Finite Q]
    (H : Supports N (sat.language : Set (List Bool))ᶜ m T S) :
    (m-219)^2 ≤ 32 * (costBits k Q T S * T) :=
  square H (fun d p _ => sat_table d p)

theorem unsat [Finite Q]
    (H : N.DecidesInTimeAndSpace encBits (sat.language : Set (List Bool))ᶜ
      (fun x => t x.length) (fun x => s x.length)) (m : ℕ) :
    (m-219)^2 ≤ 32 * (costBits k Q (t m) (s m) * t m) :=
  complement (support H m)


end Paths

end QGCT.Catalog.Split
