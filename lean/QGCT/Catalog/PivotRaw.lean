module

public import QGCT.Catalog.DeckPenalty
public import QGCT.Catalog.Single
public import QGCT.Catalog.Cone

/-!
# Separating every nonconstant first gate with a common extra bit

The ordered pairs name exactly the AND, OR and NOT gates without
repetitions. Two different names never give equal or opposite functions.
Adding one common bit to every output modulo two therefore gives every
possible pair of joint values.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Pivot

variable {n : ℕ}

abbrev Index (n : ℕ) := Fin n × Fin n

def raw (a : Index n) := Single.pair a.1 a.2

theorem raw_surj (a : Index n) (d : Bool) : ∃ y, raw a y = d := by
  by_contra h
  refine Single.nonconstant a.1 a.2 (!d) (funext fun y => ?_)
  change raw a y = !d
  have hn : raw a y ≠ d := fun he => h ⟨y,he⟩
  cases d <;> simp_all

theorem raw_not_neg (a z : Index n) : raw a ≠ Unary.neg (raw z) := by
  intro h
  by_cases hz : z.1 = z.2
  · refine Single.noninput (.inr a) ⟨z.1,?_⟩
    change (fun x => x z.1) = raw a
    rw [h]
    funext x
    simp [Unary.neg,raw,Single.pair,hz]
  by_cases ha : a.1 = a.2
  · refine Single.noninput (.inr z) ⟨a.1,?_⟩
    change (fun x => x a.1) = raw z
    rw [← Unary.neg_neg (raw z),← h]
    funext x
    simp [Unary.neg,raw,Single.pair,ha]
  have he := congrFun h (fun _ => false)
  simp only [Unary.neg,raw,Single.pair,ha,hz] at he
  split_ifs at he <;> contradiction

theorem raw_separate {a z : Index n} (hne : a ≠ z) : raw a ∉ Unary.cone (raw z) := by
  intro h
  rcases Unary.cone_cases h with he|he|⟨d,he⟩
  · exact hne (Prod.ext (Single.unique he).1 (Single.unique he).2)
  · exact raw_not_neg a z he
  exact Single.nonconstant a.1 a.2 d he

theorem raw_pair {a z : Index n} (hne : a ≠ z) (d : Bool) :
    ∃ y, (raw a y ^^ raw z y) = d := by
  by_contra h
  refine raw_separate hne ⟨fun v => v ^^ (!d), funext fun y => ?_⟩
  change (raw z y ^^ (!d)) = raw a y
  have hn : (raw a y ^^ raw z y) ≠ d := fun he => h ⟨y,he⟩
  revert hn
  cases raw a y <;> cases raw z y <;> cases d <;> decide

variable (e : Fin (n+1) ↪ Fin m)

def extract (x : BitString m) : BitString n := fun i => x (e i.succ)

def place (y : BitString n) (t : Bool) (w : BitString m) : BitString m :=
  Function.extend e (Fin.cons t y : BitString (n+1)) w

@[simp] theorem place_at (y : BitString n) (t : Bool) (w : BitString m) :
    place e y t w (e 0) = t := by
  rw [place,e.injective.extend_apply]
  rfl

@[simp] theorem extract_place (y : BitString n) (t : Bool) (w : BitString m) :
    extract e (place e y t w) = y := by
  funext i
  rw [extract,place,e.injective.extend_apply]
  simp

theorem active (i : Fin (n+1)) : e i ∉ Deck.reserveBits e :=
  fun h => Finset.mem_compl.mp h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem place_reserve (y : BitString n) (t : Bool) (w : BitString m)
    {i : Fin m} (hi : i ∈ Deck.reserveBits e) : place e y t w i = w i := by
  apply Function.extend_apply'
  rintro ⟨j,rfl⟩
  exact active e j hi

def sel (a : Index n) : BooleanFunction m := fun x => raw a (extract e x) ^^ x (e 0)

theorem mix {a z : Index n} (hne : a ≠ z) (b c : Bool) (w : BitString m) :
    ∃ x : BitString m, sel e a x = b ∧ sel e z x = c ∧
      ∀ i ∈ Deck.reserveBits e, x i = w i := by
  obtain ⟨y,hy⟩ := raw_pair hne (b ^^ c)
  refine ⟨place e y (raw a y ^^ b) w,?_,?_,fun _ hi => place_reserve e _ _ _ hi⟩
  · simp [sel]
  simp only [sel,extract_place,place_at]
  revert hy
  cases raw a y <;> cases raw z y <;> cases b <;> cases c <;> decide

end Pivot

end QGCT.Catalog
