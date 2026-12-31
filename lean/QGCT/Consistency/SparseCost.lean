module

public import QGCT.Consistency.Sparse

/-!
# Polynomially bounded preprocessing with a sparse output class

Both the output width and the actual maps may vary arbitrarily
with length. A polynomial cost bound applies to the single DAG
producing all visible bits. The query counts may depend on the
label and require a bound only in squared sum on mixed labels.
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
  {Q : (n : ℕ) → BitString (K n) → ℕ}

theorem padding {B : ℕ → ℕ} (h : PolynomiallyBounded B) :
    ∃ d, ∀ᶠ m in atTop, Master.count d m ≤ 2^m ∧
      B (Master.span d m) < 2^(Master.count d m) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  refine ⟨d,?_⟩
  filter_upwards [Master.eventually_count d,eventually_ge_atTop N] with m hm hn
  have hs : m ≤ Master.span d m := Nat.le_add_left _ _
  have hu := hN (Master.span d m) (hn.trans hs)
  have he : B (Master.span d m) ≤ ((Master.span d m+1)^d)^2 := hu.trans
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have ht : B (Master.span d m) ≤ 72*((Master.span d m+1)^d)^2 :=
    he.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨hm.trans Nat.lt_two_pow_self.le,ht.trans_lt (Master.margin hm)⟩

theorem recover_poly (ha : ∀ n, Supports (L n) n (Q n))
    (he : PolynomiallyBounded (fun n => energy (L n) n (Q n))) :
    ∃ d, ∀ᶠ m in atTop, Centered.excess Prefix.sat.language m ≤
      bill (L (Master.span d m)) (Master.span d m) := by
  obtain ⟨d,hd⟩ := padding he
  refine ⟨d,?_⟩
  filter_upwards [hd] with m hm
  exact (ha _).gate_transfer hm.1 hm.2

theorem bill_poly (hc : PolynomiallyBounded (fun n => cost (L n) n))
    (hl : PolynomiallyBounded (fun n => entries (L n) n)) :
    PolynomiallyBounded (fun n => bill (L n) n) := by
  have hb := PolynomiallyBounded.add (f := fun n => cost (L n) n)
    (g := fun n => entries (L n) n*(2*(n+cost (L n) n)+2)) hc
    (hl.mul (by fun_prop))
  apply (hb.add (g := fun _ => 4) (by fun_prop)).mono
  filter_upwards with n
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _)) _) _

theorem transfer (ha : ∀ n, Supports (L n) n (Q n))
    (hc : PolynomiallyBounded (fun n => cost (L n) n))
    (hl : PolynomiallyBounded (fun n => entries (L n) n))
    (he : PolynomiallyBounded (fun n => energy (L n) n (Q n))) :
    Prefix.sat.language ∈ PPolyOn encBits := by
  obtain ⟨d,hd⟩ := recover_poly ha he
  exact (Centered.polynomial_catalog _).mpr (((bill_poly hc hl).comp (Master.span_poly d)).mono hd)

theorem eliminate (ha : ∀ n, Supports (L n) n (fun _ => (n+1)^d))
    (hc : PolynomiallyBounded (fun n => cost (L n) n))
    (hl : PolynomiallyBounded (fun n => minority (L n) n)) :
    Prefix.sat.language ∈ PPolyOn encBits := by
  refine transfer ha hc (hl.mono (Eventually.of_forall fun _ => entries_le _ _)) ?_
  have h : PolynomiallyBounded (fun n => 36*((n+1)^d)^2) := by fun_prop
  exact (hl.mul h).mono (Eventually.of_forall fun n => minority_energy (L n) n ((n+1)^d))

end QGCT.Consistency.Signals
