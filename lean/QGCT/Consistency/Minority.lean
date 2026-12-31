module

public import QGCT.Consistency.Fibers

/-!
# Sparse labels characterize the nonuniform obstruction

Arbitrary polynomial-cost shared maps, even at unbounded visible
width, must contain unboundedly large mixed fibers if they have
only polynomially many labels on either truth value and the
fixed SAT tables have superpolynomial cost. This is an exact
equivalence with the CSLib Frontier nonuniform goal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open Filter

variable {K : ℕ → ℕ} {L : (n : ℕ) → Word → BitString (K n)}

structure SparseFamily (L : (n : ℕ) → Word → BitString (K n)) : Prop where
  gates : PolynomiallyBounded (fun n => cost (L n) n)
  labels : PolynomiallyBounded (fun n => minority (L n) n)

theorem SparseFamily.bill_poly (h : SparseFamily L) :
    PolynomiallyBounded (fun n => bill (L n) n) :=
  Signals.bill_poly h.gates (h.labels.mono (Eventually.of_forall fun _ => entries_le _ _))

theorem SparseFamily.eliminate (h : SparseFamily L)
    (ha : ∀ n, Supports (L n) n (fun _ => (n+1)^d)) :
    Prefix.sat.language ∈ PPolyOn encBits := Signals.eliminate ha h.gates h.labels

theorem SparseFamily.large (h : SparseFamily L) (hg : YonedaAI.StrongerGoal)
    {R : ℕ → ℕ} (hr : PolynomiallyBounded R) (N : ℕ) :
    ∃ n ≥ N, ∃ q > R n, Nonempty (Fiber (L n) n q) := by
  obtain ⟨d,hd⟩ := padding (h.labels.mul hr)
  by_contra hn
  apply nonuniform_sat.mp hg
  apply (Centered.polynomial_catalog _).mpr
  apply (h.bill_poly.comp (Master.span_poly d)).mono
  filter_upwards [hd,eventually_ge_atTop N] with m hm hl
  have hs : m ≤ Master.span d m := Nat.le_add_left _ _
  exact (flexible (L (Master.span d m)) hm.1 hm.2).resolve_right
    (fun hu => hn ⟨_,hl.trans hs,hu⟩)

theorem nonuniform : Prefix.sat.language ∈ PPolyOn encBits ↔
    ∃ (K : ℕ → ℕ) (L : (n : ℕ) → Word → BitString (K n)), SparseFamily L ∧
      ∃ d : ℕ, ∀ n, Supports (L n) n (fun _ => (n+1)^d) := by
  constructor
  · intro hp
    obtain ⟨f,hf,d,ha⟩ := Master.nonuniform.mp hp
    refine ⟨fun _ => 1,fun _ => bit f,⟨?_,?_⟩,d,fun n => relay (fun b => ha n b)⟩
    · simpa only [bit_cost] using (Centered.polynomial_catalog _).mp hf
    apply PolynomiallyBounded.mono (g := fun _ => 2) (by fun_prop)
    filter_upwards with n
    apply (min_le_left _ _).trans
    exact (card_le_univ _).trans_eq (by rw [BitString.card,pow_one])
  rintro ⟨_,_,h,_,ha⟩
  exact h.eliminate ha

theorem obstruction : YonedaAI.StrongerGoal ↔
    ∀ (K : ℕ → ℕ) (L : (n : ℕ) → Word → BitString (K n)), SparseFamily L →
      ∀ d : ℕ, ¬ (∀ n, Supports (L n) n (fun _ => (n+1)^d)) := by
  rw [nonuniform_sat,nonuniform]
  simp

theorem fiber_iff : YonedaAI.StrongerGoal ↔
    ∀ (K : ℕ → ℕ) (L : (n : ℕ) → Word → BitString (K n)), SparseFamily L →
      ∀ R : ℕ → ℕ, PolynomiallyBounded R → ∀ N, ∃ n ≥ N,
        ∃ q > R n, Nonempty (Fiber (L n) n q) := by
  refine ⟨fun h _ _ hs _ hr => hs.large h hr,?_⟩
  intro h
  apply obstruction.mpr
  intro K L hs d ha
  obtain ⟨n,_,q,hq,⟨C⟩⟩ := h K L hs (fun n => 36*((n+1)^d)^2) (by fun_prop) 0
  exact hq.not_ge (C.bound (ha n))

end QGCT.Consistency.Signals
