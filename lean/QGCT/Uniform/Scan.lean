module

public import QGCT.Uniform.Isolation
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded sector search for isolating predicates

The inner tests and the outer maximization use only polynomial
time in a unary clock. A single exponential padding suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open scoped Classical

namespace QGCT.Uniform.Level

namespace Isolation

def Fits (n t : ℕ) := 2^(n+1) ≤ t ∧ ∀ i ≤ n, clock i n ≤ t

variable {t n i k : ℕ} {x : Word}

theorem fits (n : ℕ) : Fits n (2 ^ ((n+1)*(n+1))) := by
  have h : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Nat.pow_le_pow_right (by decide) h,fun i hi => ?_⟩
  have hx : 2*n+2 ≤ 2^(n+1) := by
    rw [pow_succ]
    have : n < 2^n := Nat.lt_two_pow_self
    omega
  rw [clock,pow_mul]
  exact le_trans (Nat.pow_le_pow_left hx i)
    (Nat.pow_le_pow_right (by positivity) (by omega))

theorem Fits.mono (h : Fits n t) {s : ℕ} (ht : t ≤ s) : Fits n s :=
  ⟨h.1.trans ht,fun i hi => (h.2 i hi).trans ht⟩

theorem Fits.small (h : Fits n t) (hx : x.length = n) : index x < t := by
  have hs := index_add_two_le x
  rw [hx] at hs
  exact lt_of_lt_of_le (by omega) h.1

theorem Fits.word (h : Fits n t) (hi : (word i).length = n) : i < t := by
  simpa only [index_word] using h.small hi

def check (t i : ℕ) (x : Word) :=
  memReq i t x && (List.range t).all fun j =>
    !(decide ((word j).length = x.length) && memReq i t (word j)) || decide (x = word j)

def freeAt (t k : ℕ) (x : Word) :=
  (List.range k).all fun i => !(check t i x)

theorem check_iff (h : Fits x.length t) (hi : i ≤ x.length) :
    check t i x = true ↔ Isolates (requirement i) x := by
  simp only [check,Bool.and_eq_true,memReq_iff,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq]
  refine ⟨fun ⟨hx,hc⟩ => ⟨hx.2,fun y hy hy' => ?_⟩,fun hx => ⟨⟨h.2 i hi,hx.1⟩,?_⟩⟩
  · have hp := hc (index y) (h.small hy')
    rw [word_index,hy'] at hp
    exact hp.resolve_left (not_not.mpr ⟨rfl,h.2 i hi,hy⟩)
  intro j _
  exact or_iff_not_imp_left.mpr fun hj => by
    obtain ⟨hd,_,hm⟩ := not_not.mp hj
    exact hx.2 _ hm hd

theorem free_iff (h : Fits x.length t) (hk : k ≤ x.length) :
    freeAt t k x = true ↔ free x k := by
  simp only [freeAt,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.eq_false_iff,free]
  exact forall_congr' fun i => forall_congr' fun hi =>
    not_congr (check_iff h ((Nat.le_of_lt hi).trans hk))

def goodAt (q : Word × ℕ → Bool) (t n k i : ℕ) :=
  decide ((word i).length = n) && q (word i,t) && freeAt t k (word i)

variable {q : Word × ℕ → Bool} {B : Set Word}

theorem good_iff (h : Fits n t) (hk : k ≤ n)
    (hq : ∀ x : Word, x.length = n → (q (x,t) = true ↔ x ∈ B)) (i : ℕ) :
    goodAt q t n k i = true ↔ Good B n k i := by
  simp only [goodAt,Bool.and_eq_true,decide_eq_true_eq,Good]
  by_cases he : (word i).length = n
  · rw [hq _ he,free_iff (x := word i) (by rwa [he]) (by rwa [he])]
    exact and_assoc
  simp [he]

@[fun_prop]
theorem memReq_poly {α : Type} {enc : α ↪ List Bool}
    {i t : α → ℕ} {x : α → Word} (hi : ComputableInPolyTime i enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun y => memReq (i y) (t y) (x y)) enc encBool :=
  computableInPolyTime_memReq.comp (hi.prod (ht.prod hx))

set_option maxHeartbeats 1200000 in
theorem good_poly (hq : ComputableInPolyTime q (encProd encBits encUnary) encBool) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ => goodAt q p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) encBool := by
  polytime [goodAt,freeAt,check]

end Isolation
end QGCT.Uniform.Level
