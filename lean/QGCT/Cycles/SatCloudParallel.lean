module

public import QGCT.Cycles.SatCloudSigns

/-!
# Many canonical monochromatic pairs with identical raw edits

The two sign edits are common to all pairs, with the same old and
new values. Both lists are injective and all positive witness supports
are disjoint.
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


namespace PolynomialPanel

namespace Compact

structure Parallel (f : Word → Bool) (n z : ℕ) where
  yes : Fin z → Word
  no : Fin z → Word
  separated : Separated yes n
  injective : Function.Injective no
  lengths : ∀ i, (no i).length = n
  dark : ∀ i, no i ∉ sat.language
  canonical : ∀ i, Canonical (yes i) ∧ Canonical (no i)
  color : Bool
  common : ∀ i, f (yes i) = color ∧ f (no i) = color
  edits : ∃ A B C D : Word, Edge A B ∧ Edge C D ∧
    ∃ m : ℕ, ∀ i, ∃ L R : Word, L.length = m ∧
      yes i = L ++ (A ++ C) ++ R ∧ no i = L ++ (B ++ D) ++ R

def Parallel.cloud {z : ℕ} (P : Parallel f n z) (hz : 0 < z) : Cloud f n z where
  base := P.no ⟨0,hz⟩
  sample := P.yes
  base_length := P.lengths _
  sample_length := P.separated.lengths
  dark := P.dark _
  light := P.separated.positive
  same i := (P.common i).1.trans (P.common _).2.symm
  orthogonal := P.separated.disjoint

theorem canonical (p q : ℕ) (u : BitString d) : Canonical (matrixWord p q u) :=
  ⟨_,(concat (ends d ++ filler p q) (links u)).symm⟩

theorem paired {S : Finset (BitString d)} {j : Fin d} {b c : Bool}
    (hl : ∀ u : BitString d, (matrixWord p q u).length = n)
    (hS : S ⊆ matched (f ∘ matrixWord p q) j b)
    (hb : ∀ u ∈ S, u j = c) :
    Nonempty (Parallel f n S.card) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u := fun i => (e i).val
  have hu : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
  have hm (i) := hS (e i).property
  have hp (i) : bitParity (u i) = true :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (hm i)).1).1).2
  have hc (i) : f (matrixWord p q (u i)) = b :=
    (mem_filter.mp (mem_filter.mp (hm i)).1).2
  have hn (i) : f (matrixWord p q (flip j (u i))) = b :=
    ((mem_filter.mp (hm i)).2).trans (hc i)
  have hs : Separated (fun i => matrixWord p q (u i)) n :=
    ⟨fun _ => hl _,fun i => (matrix_truth _).mpr (hp i),
      fun _ _ _ h₁ h₂ => hu (orthogonal d n p q _ _ _ h₁ h₂)⟩
  obtain ⟨m,hL⟩ := location p q j
  refine ⟨⟨_,fun i => matrixWord p q (flip j (u i)),hs,
    (matrix_injective d p q).comp ((flip_twice j).injective.comp hu),
    fun _ => hl _,fun i => ?_,fun _ => ⟨canonical ..,canonical ..⟩,
    b,fun i => ⟨hc i,hn i⟩,_,_,_,_,sign_edge d j.val true c,
    sign_edge d j.val false (!c),m,fun i => ?_⟩⟩
  · rw [matrix_truth,parity_flip,hp]
    decide
  obtain ⟨L,R,hℓ,h₁,h₂⟩ := hL (u i)
  have he : u i j = c := hb _ (e i).property
  rw [he,step_halves] at h₁ h₂
  exact ⟨L,R,hℓ,h₁,h₂⟩

theorem many_pairs {M : ℕ}
    (hl : ∀ u : BitString d, (matrixWord p q u).length = n)
    (h : Threshold f n k) (hd : k+2*r < d) (hm : 16*d*M < (ball d r).card) :
    ∃ z > M, Nonempty (Parallel f n z) := by
  obtain ⟨j,b,hb⟩ := common_direction (M := 2*M) (layout _ _ _ (by omega)) hl h hd
    (by rwa [show 8*d*(2*M)=16*d*M by ring])
  let S := matched (f ∘ matrixWord p q) j b
  have ht : ∃ c : Bool, M < (S.filter fun u => u j = c).card := by
    have he := card_filter_add_card_filter_not (s := S) (fun u => u j = true)
    simp only [Bool.not_eq_true] at he
    change 2*M < S.card at hb
    by_contra! hn
    have := hn true
    have := hn false
    omega
  obtain ⟨c,hc⟩ := ht
  exact ⟨_,hc,paired (j := j) (b := b) (c := c) hl (filter_subset _ _)
    (fun _ hu => (mem_filter.mp hu).2)⟩


open Filter

theorem dimensions (n : ℕ) : 2*halfWidth n ≤ n := by
  unfold halfWidth
  have hu : (n-190)/(2*unitBudget n.size) ≤ n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have h : 2 ≤ 2*unitBudget n.size := by unfold unitBudget;omega
    exact ((Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self ..)).trans (Nat.sub_le n 190)
  omega

theorem uniform_pairs (a e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Word → Bool) (k : ℕ), Threshold f n k →
      k+2*e+4 < 2*halfWidth n → ∃ z > a*(n+1)^e, Nonempty (Parallel f n z) := by
  filter_upwards [plenty (4*a) (e+1)] with n hn
  intro f k h hk
  let r := e+1+1
  let d := 2*halfWidth n
  have hr : k+2*r < d := by unfold d r;omega
  obtain ⟨p,q,hl⟩ := panel_cover hn.1
  refine many_pairs hl h hr ?_
  have hc := Nat.pow_sub_le_descFactorial d r
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at hc
  have hz := Nat.lt_of_mul_lt_mul_right (hn.2.trans_le hc)
  calc
    _ ≤ 16*(n+1)*(a*(n+1)^e) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ((dimensions n).trans (Nat.le_succ n)))
    _ = 4*(4*a*(n+1)^(e+1)) := by ring
    _ < _ := hz.trans_le (choose_le_ball d r)

theorem synchronized (h : ∀ c, ∃ᶠ n : ℕ in atTop, ∃ k,
    Threshold f n k ∧ k+c < 2*halfWidth n) (a e N : ℕ) :
    ∃ n ≥ N, ∃ z > a*(n+1)^e, Nonempty (Parallel f n z) := by
  obtain ⟨n,⟨k,hs,hk⟩,hn,hu⟩ := ((h (2*e+4)).and_eventually
    ((eventually_ge_atTop N).and (uniform_pairs a e))).exists
  exact ⟨n,hn,hu _ _ hs (by omega)⟩

end Compact

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
