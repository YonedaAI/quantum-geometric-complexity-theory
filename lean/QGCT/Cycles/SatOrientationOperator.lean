module

public import QGCT.Cycles.SatOrientationBasis

/-!
# An involution of the input space with at most three nonzero entries per row

A pair of complementary fixed rows represents the constant one row.
Every other indicated row can be replaced by one minus itself.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

section

variable (K : Type*) [Field K] {I J : Type*} [Fintype I] [DecidableEq I]

def reflect (f : I → Bool) (u v : I) : Matrix I I K :=
  .of fun i j => if f i then
    (1 : Matrix I I K) u j + (1 : Matrix I I K) v j - (1 : Matrix I I K) i j
    else (1 : Matrix I I K) i j

theorem reflect_apply (f : I → Bool) (u v : I) (A : Matrix I J K) (i : I) (j : J) :
    (reflect K f u v * A) i j =
      if f i then A u j + A v j - A i j else A i j := by
  by_cases hi : f i = true
  · simp only [Matrix.mul_apply,reflect,Matrix.of_apply,hi,ite_true,sub_mul,add_mul,
      sum_sub_distrib,sum_add_distrib]
    simp only [← Matrix.mul_apply,Matrix.one_mul]
  simp only [Matrix.mul_apply,reflect,Matrix.of_apply,ite_eq_right hi]
  simp only [← Matrix.mul_apply,Matrix.one_mul]

theorem reflect_twice {f : I → Bool} {u v : I} (hu : f u = false) (hv : f v = false) :
    reflect K f u v * reflect K f u v = 1 := by
  ext i j
  rw [reflect_apply]
  by_cases hi : f i = true
  · simp [reflect,hu,hv,hi]
  simp [reflect,hi]

omit [Fintype I] in
theorem reflect_support (f : I → Bool) (u v i j : I)
    (h : reflect K f u v i j ≠ 0) : j = u ∨ j = v ∨ j = i := by
  by_contra! hn
  exact h (by simp [reflect,Matrix.one_apply,Ne.symm hn.1,Ne.symm hn.2.1,Ne.symm hn.2.2])

theorem reflect_constant (f : I → Bool) (u v : I) (w : J → K) :
    reflect K f u v * Matrix.of (fun _ => w) = Matrix.of (fun _ => w) := by
  ext i j
  simp [reflect_apply]

end

open Anchor (bits bits_word incidence)
open QGCT.Catalog.Split (Singletons)

theorem complement_inputs (hn : 100 < n) :
    ∃ x : Bool → BitString n,
      (∀ c, Singletons (cnfDecoder.decode (List.ofFn (x c)))) ∧
      ∀ c w, rows sat n (x c) w = true ↔ (List.ofFn w).getD 0 false = c := by
  obtain ⟨a,b,he⟩ := parameters hn
  have hl (c) := (uniform_length a b c).trans he
  refine ⟨fun c => bits _ (hl c),fun c => ?_,fun c w => ?_⟩
  · rw [bits_word,cnfDecoder.decode_enc]
    exact uniform_single a b c
  rw [rows,bits_word]
  exact uniform_check ..

def switches (R : List Bool → Bool) (b n : ℕ) (x : BitString n) :=
  change sat (cover R b) (List.ofFn x)

theorem switch_fixed (R : List Bool → Bool) (b : ℕ) {x : BitString n}
    (h : cover R b (List.ofFn x) = true) : switches R b n x = false := by
  simp [switches,change,h]

theorem incidence_rule (K : Type*) [Field K] (hR : Legal R) (b : ℕ) (x w : BitString n) :
    incidence K (preserve hR b) n x w =
      if switches R b n x then 1 - incidence K sat n x w else incidence K sat n x w := by
  simp only [incidence,Matrix.of_apply,rows,preserve,adjust_check,switches]
  have aux (e f : Bool) : (if e ^^ f then (1:K) else 0) =
      if f then 1 - (if e then 1 else 0) else (if e then 1 else 0) := by
    cases e <;> cases f <;> simp
  exact aux _ _

theorem choose_fixed (R : List Bool → Bool) {b : ℕ} (hb : 100 ≤ b) (n : ℕ) :
    ∃ u v : BitString n, switches R b n u = false ∧ switches R b n v = false ∧
      ∀ x w, switches R b n x = true →
        (rows sat n u w = true ↔ rows sat n v w = false) := by
  by_cases hs : n ≤ b
  · have he (x : BitString n) : switches R b n x = false :=
      switch_fixed _ _ ((cover_iff ..).mpr (Or.inr (Or.inl (by simpa using hs))))
    exact ⟨fun _ => false,fun _ => false,he _,he _,fun x _ hx => by simp [he x] at hx⟩
  obtain ⟨y,hy,hp⟩ := complement_inputs (show 100 < n by omega)
  have hm (c) : switches R b n (y c) = false :=
    switch_fixed _ _ ((cover_iff ..).mpr (Or.inr (Or.inr (hy c))))
  refine ⟨_,_,hm true,hm false,fun _ w _ => ?_⟩
  rw [Bool.eq_false_iff,ne_eq,hp,hp,Bool.not_eq_false]

theorem move_incidence (K : Type*) [Field K] (hR : Legal R) {b : ℕ} {u v : BitString n}
    (he : ∀ x w, switches R b n x = true →
      (rows sat n u w = true ↔ rows sat n v w = false)) :
    reflect K (switches R b n) u v * incidence K sat n = incidence K (preserve hR b) n := by
  ext x w
  rw [reflect_apply,incidence_rule]
  by_cases hx : switches R b n x = true
  · rw [ite_eq_left hx,ite_eq_left hx]
    have h1 : incidence K sat n u w + incidence K sat n v w = 1 := by
      simp only [incidence,Matrix.of_apply,he x w hx]
      cases rows sat n v w <;> simp
    rw [h1]
  rw [ite_eq_right hx,ite_eq_right hx]

theorem involution (K : Type*) [Field K] (hR : Legal R) {b : ℕ} (hb : 100 ≤ b) (n : ℕ) :
    ∃ u v : BitString n, let U := reflect K (switches R b n) u v
      U * U = 1 ∧ U * incidence K sat n = incidence K (preserve hR b) n := by
  obtain ⟨u,v,hu,hv,he⟩ := choose_fixed R hb n
  exact ⟨u,v,reflect_twice K hu hv,move_incidence K hR he⟩

end Orientation

end PrefixGeometry

end QGCT.Cycles
