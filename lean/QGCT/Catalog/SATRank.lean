module

public import QGCT.Catalog.SATCut
public import QGCT.TensorPricing.Bond

/-!
# Exponential rank of exact left and right context tables

The rejection table has a full identity submatrix on the explicit
fixed-length SAT words. A factorization of the acceptance table of
width r gives one of the rejection table of width r+1.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Matrix

variable {L : Set (List Bool)} {t k : ℕ}
variable (K : Type*) [Field K]

def reject (L : Set (List Bool)) (m k : ℕ) :
    Matrix (BitString k) (BitString (m-k)) K :=
  .of fun x y => if List.ofFn x ++ List.ofFn y ∈ L then 0 else 1

def accept (L : Set (List Bool)) (m k : ℕ) :
    Matrix (BitString k) (BitString (m-k)) K :=
  .of fun x y => if List.ofFn x ++ List.ofFn y ∈ L then 1 else 0

theorem words {w : List Bool} (h : w.length = k) :
    ∃ x : BitString k, List.ofFn x = w := by
  subst k
  exact ⟨w.get,List.ofFn_get _⟩

theorem Table.identity (h : Table L d p) (ht : t ≤ 11*p)
    (h₁ : m = span d p) (h₂ : k = 8*d+19+t) :
    ∃ (r : Name d → BitString k) (s : Name d → BitString (m-k)),
      (reject K L m k).submatrix r s = 1 := by
  subst m k
  choose r hr using fun i : Name d => words (first_length ht i)
  choose s hs using fun j : Name d => words (last_length ht j)
  refine ⟨r,s,?_⟩
  ext i j
  simp [reject,hr,hs,h.cut,Matrix.one_apply]

theorem Table.rank (h : Table L d p) (ht : t ≤ 11*p)
    (h₁ : m = span d p) (h₂ : k = 8*d+19+t) :
    2^d ≤ (reject K L m k).rank := by
  obtain ⟨r,s,he⟩ := h.identity K ht h₁ h₂
  have hh := rank_submatrix_le_of_finite_width (reject K L m k) r s
  rw [he,rank_one,Fintype.card_fin] at hh
  exact hh

theorem sat_rank (hm : 203 ≤ m) :
    2^((m-203)/16) ≤ (reject K sat.language m (m/2)).rank := by
  obtain ⟨d,p,he,_,hd⟩ := exact_length hm
  unfold span at he
  refine le_trans (Nat.pow_le_pow_right (by decide) (show (m-203)/16 ≤ d by omega)) ?_
  exact (sat_table d p).rank K (show (11*p)/2 ≤ 11*p by omega) he.symm (by omega)

open QGCT.TensorPricing (Carries carries_rank)

theorem complement (h : Carries (accept K L m k) b) :
    Carries (reject K L m k) (b+1) := by
  obtain ⟨X,Y,he⟩ := h
  let U : Matrix (BitString k) (Fin (b+1)) K := .of fun x => Fin.cons 1 (X x)
  let V : Matrix (Fin (b+1)) (BitString (m-k)) K :=
    .of (Fin.cons (fun _ => 1) (fun i y => -Y i y))
  refine ⟨U,V,?_⟩
  ext x y
  have ha := congrArg (fun A => A x y) he
  simp only [Matrix.mul_apply,accept,of_apply] at ha
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [U,V,of_apply,Fin.cons_zero,Fin.cons_succ,one_mul,mul_neg,
    Finset.sum_neg_distrib,← ha,reject]
  split <;> simp

theorem accept_rank (L : Set (List Bool)) (m k : ℕ) :
    (reject K L m k).rank ≤ (accept K L m k).rank + 1 :=
  (complement K (carries_rank _)).lower

theorem sat_accept (hm : 203 ≤ m) :
    2^((m-203)/16) ≤ (accept K sat.language m (m/2)).rank + 1 :=
  (sat_rank K hm).trans (accept_rank K _ _ _)

theorem match_rank {i : ℕ} (h : Matches sat m i) (h₀ : 203 ≤ m) :
    2^((m-203)/16) ≤ (reject K (Uniform.Search.base i) m (m/2)).rank := by
  obtain ⟨d,p,he,_,hd⟩ := exact_length h₀
  have hh := matches_table h he.le
  unfold span at he
  refine le_trans (Nat.pow_le_pow_right (by decide) (show (m-203)/16 ≤ d by omega)) ?_
  exact hh.rank K (show (11*p)/2 ≤ 11*p by omega) he.symm (by omega)

end QGCT.Catalog.Split
