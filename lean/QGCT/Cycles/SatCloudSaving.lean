module

public import QGCT.Cycles.SatCloudTerminalMinimax

/-!
# Coordinatewise degree savings on products of raw intervals

A product of two degree deficits saves their sum. A function with
larger saving than its length is required to vanish on that slice.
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

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

def point (x y : Word) := decide (y=x)

def block (n : ℕ) (g h : Word → Bool) (z : Word) := g (z.take n) * h (z.drop n)

theorem block_eval (g h : Word → Bool) (x y : Word) :
    block x.length g h (x ++ y) = g x * h y := by rw [block,List.take_left,List.drop_left]

theorem point_eval (x y u v : Word) (he : u.length = x.length) :
    point (x ++ y) (u ++ v) = point x u * point y v := by
  have hh : u ++ v = x ++ y ↔ u = x ∧ v = y := by
    constructor
    · intro h
      exact ⟨by
          have ht := congrArg (List.take x.length) h
          rw [List.take_left,← he,List.take_left] at ht
          exact ht, by
          have hd := congrArg (List.drop x.length) h
          rw [List.drop_left,← he,List.drop_left] at hd
          exact hd⟩
    rintro ⟨rfl,rfl⟩
    rfl
  by_cases hu : u = x <;> by_cases hv : v = y <;> simp [point,hh,hu,hv] <;> rfl

theorem low_take (hg : Low n k g) (m : ℕ) : Low (n+m) k (fun y => g (y.take n)) := by
  obtain ⟨t,F,hF,he⟩ := hg
  refine ⟨_,fun i y => F i (y.take n),fun i => ?_,fun y hy => he _ (by simp [hy])⟩
  obtain ⟨S,hS,h⟩ := hF i
  refine ⟨S.image (Fin.castAdd m),card_image_le.trans hS,
    fun x y hx hy hw => h _ _ (by simp [hx]) (by simp [hy]) (fun j hj => ?_)⟩
  rw [List.getElem?_take_of_lt j.isLt,List.getElem?_take_of_lt j.isLt]
  exact hw _ (mem_image_of_mem _ hj)

theorem low_drop (hg : Low n k g) (m : ℕ) : Low (m+n) k (fun y => g (y.drop m)) := by
  obtain ⟨t,F,hF,he⟩ := hg
  refine ⟨_,fun i y => F i (y.drop m),fun i => ?_,fun y hy => he _ (by simp [hy])⟩
  obtain ⟨S,hS,h⟩ := hF i
  refine ⟨S.image (Fin.natAdd m),card_image_le.trans hS,
    fun x y hx hy hw => h _ _ (by simp [hx]) (by simp [hy]) (fun j hj => ?_)⟩
  rw [List.getElem?_drop,List.getElem?_drop]
  exact hw _ (mem_image_of_mem _ hj)

theorem low_any (n : ℕ) (g : Word → Bool) : Low n n g := by
  refine Low.local_term ⟨univ,by simp,fun x y hx hy hh => congrArg g ?_⟩
  apply List.ext_getElem
  · omega
  intro i hi hi'
  have he := hh ⟨i,by omega⟩ (mem_univ _)
  simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.some.injEq]
    using he

def Save (n d : ℕ) (g : Word → Bool) := Low n (n-d) g ∧
  (n < d → ∀ y : Word, y.length = n → g y = 0)

theorem save_zero (n d : ℕ) : Save n d (fun _ => 0) := ⟨Low.constant ..,fun _ _ _ => rfl⟩

theorem save_any (n : ℕ) (g : Word → Bool) : Save n 0 g :=
  ⟨low_any n g,fun h => False.elim (Nat.not_lt_zero n h)⟩

theorem Save.congr (hg : Save n d g) (he : ∀ y : Word, y.length = n → h y = g y) :
    Save n d h := ⟨hg.1.congr he, fun hs _ hy => (he _ hy).trans (hg.2 hs _ hy)⟩

theorem Save.add (hg : Save n d g) (hh : Save n d h) :
    Save n d (fun y => g y + h y) :=
  ⟨hg.1.add hh.1,fun hs y hy => by dsimp;rw [hg.2 hs _ hy,hh.2 hs _ hy,zero_add]⟩

theorem Save.block (hg : Save n d g) (hh : Save m s h) :
    Save (n+m) (d+s) (Interpolate.block n g h) := by
  by_cases hn : n < d
  · refine (save_zero ..).congr fun y hy => ?_
    rw [Interpolate.block,hg.2 hn _ (by simp [hy]),zero_mul]
  by_cases hm : m < s
  · refine (save_zero ..).congr fun y hy => ?_
    rw [Interpolate.block,hh.2 hm _ (by simp [hy]),mul_zero]
  exact ⟨((low_take hg.1 m).mul (low_drop hh.1 n)).mono (by omega),fun he => by omega⟩


theorem pair_bit (u v : Bool) :
    Save 1 1 (fun z => point [u] z + point [v] z) := by
  refine ⟨(Low.constant 1 0 (point [u] [true] + point [v] [true])).congr ?_,
    fun hh => (Nat.lt_irrefl _ hh).elim⟩
  intro z hz
  match z with
  | [] => contradiction
  | _b::_c::_ => simp at hz
  | [b] => cases b <;> cases u <;> cases v <;> decide

theorem pair_save (x y : Word) (hy : y.length = x.length) :
    Save x.length 1 (fun z => point x z + point y z) := by
  induction x generalizing y with
  | nil =>
    obtain rfl : y = [] := List.length_eq_zero_iff.mp hy
    exact (save_zero ..).congr fun z _ => BooleanRing.add_self _
  | cons u x ih =>
    cases y with
    | nil => simp at hy
    | cons v y =>
      have ht : y.length = x.length := Nat.succ.inj hy
      have ha := (pair_bit u v).block (save_any x.length (point x))
      have hb := (save_any 1 (point [v])).block (ih y ht)
      rw [List.length_cons,Nat.add_comm x.length 1]
      refine (ha.add hb).congr fun z hz => ?_
      let z₁ := z.take 1
      let z₂ := z.drop 1
      have he : z₁.length = 1 := by simp [z₁,hz]
      have hf : z₁ ++ z₂ = z := List.take_append_drop 1 z
      have hh (b : Bool) (w : Word) : point (b::w) z = point [b] z₁ * point w z₂ := by
        exact (congrArg (point (b::w)) hf.symm).trans (point_eval [b] w z₁ z₂ he)
      change _ + _ = _ + _
      rw [hh,hh]
      change _ = (point [u] z₁ + point [v] z₁)*point x z₂ +
        point [v] z₁*(point x z₂ + point y z₂)
      rw [add_mul,mul_add,add_assoc _ (point [v] z₁ * point x z₂),
        ← add_assoc (point [v] z₁ * point x z₂),BooleanRing.add_self,zero_add]

end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
