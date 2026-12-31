module

public import QGCT.Cycles.SatCloudInteraction

/-!
# A common two-sign phase test for all fresh placements

Once the signs avoid a single exception set, the determinant is
exactly −2 on every positive suffix and zero on every negative
suffix, simultaneously across all blocks and all lengths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Control

namespace Square

variable {x : Word} {j : Fin q} {c : Bool} {z : BitString r}

def statistic (r : ℕ) (w : BitString n) : BitString r :=
  fun i => first (r+1) w i.succ

theorem forced {u v : Bool} {w : BitString n}
    (h : Relay.row n (box b n j z x u v) w = true) : statistic r w = z := by
  have ht : first (r+1) w = mark z := force_first (block_inj ..) h
  funext i
  rw [statistic,ht,mark,Fin.cons_succ]

theorem readout_iff (h : Law f n c (statistic r) z)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) (u v : Bool) :
    readout f b n j z x u v ≠ c ↔ u = false ∧ v = false ∧ x ∈ sat.language :=
  (h _ (box_length j z x u v hb hn) (fun _ hw => forced hw)).symm.trans
    (box_fresh z u v hj)

theorem determinant (h : Law f n c (statistic r) z)
    (hb : q*(r+1) ≤ 2^b) (hn : x.length + space b r ≤ n)
    (hj : j ∉ collisions b (r+1) q x) :
    (phase (readout f b n j z x)).det = if x ∈ sat.language then -2 else 0 := by
  have he (u v : Bool) := readout_iff h hb hn hj u v
  split
  · rename_i hp
    apply det_single ((he false false).mpr ⟨rfl,rfl,hp⟩)
    · exact not_ne_iff.mp fun hh => Bool.false_ne_true ((he _ _).mp hh).2.1.symm
    · exact not_ne_iff.mp fun hh => Bool.false_ne_true ((he _ _).mp hh).1.symm
    exact not_ne_iff.mp fun hh => Bool.false_ne_true ((he _ _).mp hh).1.symm
  rename_i hp
  exact det_const (c := c) fun _ _ => not_ne_iff.mp fun hh => hp ((he _ _).mp hh).2.2

def Stencil (f : Word → Bool) (n r : ℕ) (z : BitString r) :=
  ∀ (b q : ℕ) (j : Fin q) (x : Word),
    q*(r+1) ≤ 2^b → x.length + space b r ≤ n → j ∉ collisions b (r+1) q x →
    (phase (readout f b n j z x)).det = if x ∈ sat.language then -2 else 0

def losses (f : Word → Bool) (n r : ℕ) :=
  univ.filter fun z : BitString r => ¬ Stencil f n r z

theorem stencil_cap {M : ℕ} (h : Cap f n M) (hr : r+1 ≤ 2^b)
    (hn : space b r ≤ n) (hs : M < 2^r) : (losses f n r).card ≤ M := by
  have ht : (r+1)*(8*b+19)+24 ≤ n := by
    unfold space reserve at hn
    nlinarith only [hn,Nat.zero_le b]
  have hc := (h.uniform_first hr ht hs).1
  refine (card_le_card ?_).trans (h.laws (by omega) hc (statistic r))
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hz).2 ?_⟩
  exact fun _ _ _ _ hb hn hj => determinant he hb hn hj

theorem defects_cap {M : ℕ} (h : Cap f n M) (hb : q*(r+1) ≤ 2^b)
    (hn : x.length + space b r ≤ n) (hj : j ∉ collisions b (r+1) q x)
    (hx : x ∈ sat.language) (hs : M < 2^r) :
    (defects f b n r j x).card ≤ M := by
  refine (card_le_card ?_).trans (stencil_cap h
    ((Nat.le_mul_of_pos_left _ (Nat.zero_le _ |>.trans_lt j.isLt)).trans hb)
    ((Nat.le_add_left ..).trans hn) hs)
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun he =>
    (mem_filter.mp hz).2 ((he _ _ _ _ hb hn hj).trans (ite_eq_left hx))⟩

open Filter

theorem eventual_space (d a : ℕ) :
    ∀ᶠ n : ℕ in atTop, space (address d a n) (bits d a n) ≤ n := by
  let b := fun s : ℕ => (s*(a+2)+(2*Uniform.exponent d a).size)+1
  have hp : PolynomiallyBounded (fun s : ℕ =>
      2*((7+s*(d*2+a)+1+2)*(8*b s+19)+620+(8*b s+19))) := by unfold b;fun_prop
  obtain ⟨u,hu⟩ := eventually_atTop.mp hp.eventually_lt_two_pow
  filter_upwards [eventually_ge_atTop (2^u),eventually_ge_atTop 1] with n hn hn'
  exact Nat.le_of_mul_le_mul_left
    ((hu _ (Nat.lt_size.mpr hn).le).le.trans (length_power hn')) (by decide : 0 < 2)

theorem assisted (h : Assisted f d) (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, (losses f n (bits d a n)).card ≤ Uniform.cap d n := by
  filter_upwards [eventual_space d a,eventually_ge_atTop 1] with n hn hv
  have hr := (Nat.le_mul_of_pos_left _ (by unfold Uniform.rows;positivity :
    0 < Uniform.rows a n)).trans (fit d a hv)
  apply stencil_cap (fun _ C => C.bound h) hr hn
  have hs := Uniform.enough_signs d a n
  rw [bits,pow_succ]
  exact ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*(n+1)^a)).trans_lt hs).trans_le
    (Nat.le_mul_of_pos_right _ (by decide))

end Square

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
