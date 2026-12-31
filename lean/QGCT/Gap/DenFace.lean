module

public import QGCT.Gap.BackgroundAntitone

/-!
# Counting the three possible helpers of a disjunction

A cross-check between unordered pair counts and the original
multiset cover constraints. All three indices are distinct.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {u : Pairs n} {x y z : Fin n} {ι : Type} [Fintype ι]

structure Face (n : ℕ) where
  x : Fin n
  y : Fin n
  z : Fin n
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

def Face.triple (A : Face n) : Triple n :=
  ⟨{A.x,A.y,A.z},by rw [card_insert_of_notMem (by simp [A.xy,A.xz]),card_pair A.yz]⟩

def num (u : Pairs n) (x y : Fin n) := u.countP (fun D => D.val = {x,y})

@[simp] theorem num_add (u v : Pairs n) (x y : Fin n) :
    num (u+v) x y = num u x y + num v x y := Multiset.countP_add _ _ _

@[simp] theorem num_single (D : Pair n) (x y : Fin n) :
    num {D} x y = if D.val = {x,y} then 1 else 0 := by
  change num (D ::ₘ 0) x y = _
  rw [num,Multiset.countP_cons]
  simp

theorem num_symm (u : Pairs n) (x y : Fin n) : num u x y = num u y x := by
  unfold num
  simp only [pair_comm x y]

theorem pair_eq {a b : Fin n} (h : x ≠ y) :
    ({x,y} : Finset (Fin n)) = {a,b} ↔ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  constructor
  · intro he
    have hx : x ∈ ({a,b} : Finset (Fin n)) := he ▸ mem_insert_self _ _
    have hy : y ∈ ({a,b} : Finset (Fin n)) := by rw [← he]; simp
    simp only [mem_insert,mem_singleton] at hx hy
    grind
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  rw [pair_comm]

namespace Face

variable (P : Face n)

def load (u : Pairs n) := num u P.x P.y + num u P.x P.z + num u P.y P.z

theorem side (D : Pair n) : Hit P.triple D ↔
    D.val = {P.x,P.y} ∨ D.val = {P.x,P.z} ∨ D.val = {P.y,P.z} := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp D.property
  change D.val ⊆ ({P.x,P.y,P.z} : Finset (Fin n)) ↔ _
  rw [he,pair_eq hab,pair_eq hab,pair_eq hab]
  have hu : ({a,b} : Finset (Fin n)) ⊆ {P.x,P.y,P.z} ↔
      a ∈ ({P.x,P.y,P.z} : Finset (Fin n)) ∧ b ∈ ({P.x,P.y,P.z} : Finset (Fin n)) := by
    constructor
    · exact fun h => ⟨h (by simp),h (by simp)⟩
    rintro ⟨ha,hb⟩ i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ha
    exact mem_singleton.mp hi ▸ hb
  rw [hu]
  simp only [mem_insert,mem_singleton]
  have := P.xy
  have := P.xz
  have := P.yz
  grind

theorem unique (D : Pair n) :
    (D.val = {P.x,P.y} → D.val ≠ {P.x,P.z} ∧ D.val ≠ {P.y,P.z}) ∧
    (D.val = {P.x,P.z} → D.val ≠ {P.y,P.z}) := by
  have h₁ : ({P.x,P.y} : Finset (Fin n)) ≠ {P.x,P.z} := by
    simp [pair_eq P.xy,P.xz,P.yz]
  have h₂ : ({P.x,P.y} : Finset (Fin n)) ≠ {P.y,P.z} := by
    simp [pair_eq P.xy,P.xy,P.xz]
  have h₃ : ({P.x,P.z} : Finset (Fin n)) ≠ {P.y,P.z} := by
    simp [pair_eq P.xz,P.xy,P.xz]
  grind

theorem one (D : Pair n) : multiplicity P.triple {D} = P.load {D} := by
  have := P.unique D
  rw [load,multiplicity_one,P.side,num_single,num_single,num_single]
  split_ifs <;> grind

theorem count (u : Pairs n) : multiplicity P.triple u = P.load u := by
  induction u using Multiset.induction_on with
  | empty => simp [load,num]
  | cons D u ih =>
    rw [← Multiset.singleton_add,multiplicity_add,P.one,ih]
    simp only [load,num_add]
    omega

end Face

end QGCT.Gap.Cover.Separate
