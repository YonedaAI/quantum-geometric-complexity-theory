module

public import QGCT.Walsh.Distance
public import QGCT.Walsh.Columns

/-!
# A low-rank approximation forces a large class of disjoint witnesses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Cslib.BitString (signVal)

def signs (f : Word → Bool) (d p q : ℕ) (b : Bool) : Board d :=
  Matrix.of fun x y => signVal (f (test p q b x y))

def keep (f : Word → Bool) (d p q : ℕ) (c : Bool) :=
  univ \ errors f d p q c

theorem total (f : Word → Bool) (d p q : ℕ) (c : Bool) :
    (keep f d p q c).card + (errors f d p q c).card = 2^d := by
  simpa only [keep,card_univ,BitString,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    using card_sdiff_add_card_eq_card (subset_univ (errors f d p q c))

theorem block {c : Bool} (hc : Uniform f (width d p q) c)
    (b : Bool) {y : BitString d} (hy : y ∈ keep f d p q c) (x : BitString d) :
    signs f d p q b x y = exactMatrix (c ^^ b) x y := by
  simp only [signs,Matrix.of_apply,exactMatrix,kernel,
    Bool.xor_assoc]
  rw [on_column hc (mem_sdiff.mp hy).2 b x]

theorem lower {c : Bool} (hc : Uniform f (width d p q) c) (b : Bool) (A : Board d) :
    (2:ℝ)^d * (keep f d p q c).card ≤
      (2:ℝ)^d * A.rank + loss A (signs f d p q b) univ := by
  apply (distance A (c ^^ b) _).trans
  apply add_le_add_right
  rw [loss_eq A _ (signs f d p q b) _ (fun j hj i => (block hc b hj i).symm)]
  exact loss_mono _ _ (subset_univ _)

theorem force_cloud (f : Word → Bool) (p q : ℕ) (b : Bool) (A : Board d)
    (hr : 2*r < 2^d)
    (h : (2:ℝ)^d * (A.rank + (r:ℝ)) + loss A (signs f d p q b) univ < ((2:ℝ)^d)^2) :
    ∃ s > r, Nonempty (Cloud f (width d p q) s) := by
  rcases crossing f d p q with ⟨c,hc,hp⟩|⟨m,hm,hp⟩
  · refine ⟨_,?_,hp⟩
    by_contra! he
    have ht := total f d p q c
    have hh : (2:ℝ)^d ≤ (keep f d p q c).card + (r:ℝ) := by
      exact_mod_cast (show 2^d ≤ (keep f d p q c).card + r by omega)
    have hn := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^d)
    nlinarith only [hn,lower hc b A,h]
  exact ⟨m,by omega,hp⟩

theorem transfer (h : resources f (width d p q) t) (ht : 72*t^2 < 2^d)
    (b : Bool) (A : Board d) :
    ((2:ℝ)^d)^2 ≤ (2:ℝ)^d * (A.rank + 36*(t:ℝ)^2) + loss A (signs f d p q b) univ := by
  by_contra! hn
  have he : ((36*t^2:ℕ):ℝ) = 36*(t:ℝ)^2 := by push_cast; rfl
  rw [←he] at hn
  obtain ⟨s,hs,⟨C⟩⟩ := force_cloud f p q b A (by omega) hn
  exact hs.not_ge (cap h C)

theorem rank_bound (h : resources f (width d p q) t) (ht : 72*t^2 < 2^d) (b : Bool) :
    2^d ≤ (signs f d p q b).rank + 36*t^2 := by
  have he := transfer h ht b (signs f d p q b)
  rw [sq] at he
  simp [loss] at he
  exact_mod_cast he
end QGCT.Walsh
