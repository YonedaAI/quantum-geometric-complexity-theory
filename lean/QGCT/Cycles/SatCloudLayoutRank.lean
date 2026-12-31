module

public import QGCT.Cycles.SatCloudWeave
public import Mathlib.Data.Nat.Dist

/-!
# Arbitrary bit partitions of a comparison family

Each matched pair separated by a partition gives one freely chosen
bit of an identity minor. The two endpoints of a pair may occur in
either order.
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

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Layout
open Line
variable {K : Type*} [Field K] {φ : Bool → K} {η : Rate}

variable {σ : Equiv.Perm (Fin n)}

structure Comparison (f : Word → Bool) (n d : ℕ) (c : Bool) where
  left : Fin d → ℕ
  right : Fin d → ℕ
  leftBound : ∀ i, left i < n
  rightBound : ∀ i, right i < n
  base : BitString d → Word
  length : ∀ x, (base x).length = n
  test : ∀ (s : ℕ → Bool) (x y : BitString d),
    f (weave s (base x) (base y)) = c ↔ ∀ i, s (left i) ≠ s (right i) → x i = y i

namespace Comparison
variable (C : Comparison f n d c) (σ : Equiv.Perm (Fin n)) (k : ℕ)

def crossing := univ.filter fun i => side σ k (C.left i) ≠ side σ k (C.right i)

def extend (x : C.crossing σ k → Bool) : BitString d :=
  fun i => if h : i ∈ C.crossing σ k then x ⟨i,h⟩ else false

def sample (x : C.crossing σ k → Bool) := read σ.symm (C.base (C.extend σ k x))

theorem sample_length (x : C.crossing σ k → Bool) : (C.sample σ k x).length = n :=
  read_length ..

theorem comparison (hk : k ≤ n) (x y : C.crossing σ k → Bool) :
    ordered f σ ((C.sample σ k x).take k ++ (C.sample σ k y).drop k) = c ↔ x = y := by
  rw [ordered,Function.comp_apply,sample,sample,weave_read _ (C.length _) (C.length _) hk,C.test]
  constructor
  · intro h
    funext i
    have he := h i.val (mem_filter.mp i.property).2
    simpa only [extend,dite_eq_left i.property] using he
  rintro rfl i _
  rfl

theorem minor (K : Type*) [Field K] (hk : k ≤ n) :
    2^(C.crossing σ k).card ≤ (reject K (truth (ordered f σ) c) n k).rank := by
  let I := C.crossing σ k → Bool
  have hl (x : I) : ((C.sample σ k x).take k).length = k := by
    simp [sample_length,min_eq_left hk]
  have hr (x : I) : ((C.sample σ k x).drop k).length = n-k := by simp [sample_length]
  choose u hu using fun i => QGCT.Catalog.Split.words (hl i)
  choose v hv using fun i => QGCT.Catalog.Split.words (hr i)
  have he : (reject K (truth (ordered f σ) c) n k).submatrix u v = 1 := by
    ext i j
    simp only [submatrix_apply,reject,of_apply,hu,hv,truth,Set.mem_ofPred_eq,Ne,
      C.comparison σ k hk,Matrix.one_apply]
    split_ifs <;> simp_all
  have ht := Matrix.rank_submatrix_le_of_finite_width
    (reject K (truth (ordered f σ) c) n k) u v
  rw [he,Matrix.rank_one] at ht
  simpa [I] using ht

theorem rate (hη : η.Calibrated) (hφ : Function.Injective φ) (hk : k ≤ n) :
    ((C.crossing σ k).card : ℝ) ≤ η.pay (slice (φ ∘ ordered f σ) k (n-k)).rank + 1 := by
  have ht := (C.minor σ k K hk).trans (scalar_rank hφ _ _ _ _)
  cases hd : (C.crossing σ k).card with
  | zero => simp only [Nat.cast_zero]; exact add_nonneg (η.nonneg _) zero_le_one
  | succ d =>
    rw [hd,pow_succ] at ht
    have hh : 2^d ≤ (slice (φ ∘ ordered f σ) k (n-k)).rank := by omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((hη _).symm.le.trans (η.mono hh)) _

end Comparison


theorem distance (σ : Equiv.Perm (Fin n)) (ha : a < n) (hb : b < n) :
    ∑ k ∈ range (n+1), (if side σ k a ≠ side σ k b then 1 else 0 : ℕ) =
    Nat.dist (place σ a) (place σ b) := by
  have he : (range (n+1)).filter (fun k => side σ k a ≠ side σ k b) =
      Ico (min (place σ a) (place σ b)+1) (max (place σ a) (place σ b)+1) := by
    have hs := place_lt σ ha
    have ht := place_lt σ hb
    ext k
    rw [mem_filter,mem_range,mem_Ico,side,side]
    by_cases hu : place σ a < k <;> by_cases hv : place σ b < k <;>
      simp only [hu,hv,decide_true,decide_false] <;> simp <;> omega
  rw [← sum_filter,he,sum_const,Nat.card_Ico,smul_eq_mul,mul_one,Nat.dist_eq_max_sub_min]
  omega

namespace Comparison
variable (C : Comparison f n d c) (σ : Equiv.Perm (Fin n))

def stretch := ∑ i, Nat.dist (place σ (C.left i)) (place σ (C.right i))

theorem total : ∑ k ∈ range (n+1), (C.crossing σ k).card = C.stretch σ := by
  simp only [crossing,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => distance σ (C.leftBound i) (C.rightBound i)

theorem pay (hη : η.Calibrated) (hφ : Function.Injective φ) :
    (C.stretch σ : ℝ) ≤ price η (φ ∘ ordered f σ) n + (n+1:ℝ) := by
  rw [← C.total,Nat.cast_sum]
  refine (sum_le_sum (s := range (n+1)) fun k hk => C.rate σ k hη hφ
    (Nat.le_of_lt_succ (mem_range.mp hk))).trans_eq ?_
  simp [price,sum_add_distrib]

end Comparison

open QGCT.Catalog.Split (cells cells_length)

def framed (A B C : Word) (u v : BitString d) :=
  A ++ (cells (List.ofFn u) ++ (B ++ (cells (List.ofFn v) ++ C)))

def pick (s : ℕ → Bool) (a : ℕ) (u v : BitString d) : BitString d :=
  fun i => if s (a+(8*i.val+7)) then u i else v i

theorem framed_length (A B C : Word) (u v : BitString d) :
    (framed A B C u v).length = A.length + 8*d + B.length + 8*d + C.length := by
  simp only [framed,List.length_append,cells_length,List.length_ofFn]
  omega

theorem weave_frame (s : ℕ → Bool) (A B C : Word) (u v : BitString d) :
    weave s (framed A B C u u) (framed A B C v v) =
      framed A B C (pick s A.length u v) (pick s (A.length+8*d+B.length) u v) := by
  unfold framed
  have he : (cells (List.ofFn u)).length = (cells (List.ofFn v)).length := by simp
  have ht : (List.ofFn u).length = (List.ofFn v).length := by simp
  rw [weave_append _ rfl,weave_self,weave_append _ he,weave_append _ rfl,weave_self,
    weave_append _ he,weave_self,weave_cells _ ht,weave_cells _ ht,weave_ofFn,weave_ofFn]
  unfold pick
  simp only [cells_length,List.length_ofFn,Nat.add_assoc]

theorem pick_eq (s : ℕ → Bool) (a b : ℕ) (u v : BitString d) :
    pick s a u v = pick s b u v ↔
      ∀ i : Fin d, s (a+(8*i.val+7)) ≠ s (b+(8*i.val+7)) → u i = v i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  unfold pick
  cases s (a+(8*i.val+7)) <;> cases s (b+(8*i.val+7)) <;> simp [eq_comm]

def of_frame (A B C : Word)
    (he : A.length+8*d+B.length+8*d+C.length = n)
    (hf : ∀ u v : BitString d, f (framed A B C u v) = c ↔ u = v) :
    Comparison f n d c where
  left := fun i => A.length+(8*i.val+7)
  right := fun i => A.length+8*d+B.length+(8*i.val+7)
  leftBound := fun i => by omega
  rightBound := fun i => by omega
  base := fun i => framed A B C i i
  length := fun i => (framed_length ..).trans he
  test := by
    intro s u v
    rw [weave_frame,hf,pick_eq]

end Layout

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
