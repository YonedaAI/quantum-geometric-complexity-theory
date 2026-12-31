module

public import QGCT.Consistency.DecodeCost
public import QGCT.Consistency.RobustGates

/-!
# Arbitrary visible maps on the fixed SAT language

The shared gate cost is charged only for computing the k bits.
All continuations on just one pinned prefix need to have their
SAT status determined by those bits. The decoder on them may be
any function and is uncharged, even when k grows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


def cost (G : Word → BitString k) (n : ℕ) : ℕ :=
  complexity interpretation (fun u : BitString n => G (List.ofFn u))

def Separates (G : Word → BitString k) (tag : BitString r) (n : ℕ) :=
  ∀ x y : Word, InClass tag x → InClass tag y → x.length = n → y.length = n →
    G x = G y → (x ∈ Prefix.sat.language ↔ y ∈ Prefix.sat.language)

def charge (m k : ℕ) := (251*(m-154-k)+124)/125

def indicator (G : Word → BitString k) (tag : BitString r) (n : ℕ) (b : BitString k) :=
  decide (∃ x : Word, InClass tag x ∧ x.length = n ∧ x ∈ Prefix.sat.language ∧ G x = b)

theorem Separates.decodes (h : Separates G tag n) :
    Decodes (indicator G tag n ∘ G) n false (Locks.code tag) := by
  intro x hx
  simp only [Function.comp_apply,indicator,Bool.not_eq_false,decide_eq_true_eq]
  exact ⟨fun ⟨y,hy,hl,hp,he⟩ => (h y _ hy ⟨x,rfl⟩ hl hx he).mp hp,
    fun hp => ⟨_,⟨x,rfl⟩,hx,hp,rfl⟩⟩

theorem Separates.positive (h : Separates G tag n) (hn : extent r+25 ≤ n) : 1 ≤ k := by
  obtain ⟨⟨x,hx,hp⟩,⟨y,hy,hm⟩⟩ := both tag hn
  by_contra hu
  have he : G (Locks.code tag ++ x) = G (Locks.code tag ++ y) := funext fun i => by have := i.isLt; omega
  exact hm ((h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy he).mp hp)

theorem inequality (h : Separates G tag n) :
    251*(n-extent r-154) ≤ 125*cost G n + 251*k := by
  by_cases hn : extent r+156 ≤ n
  swap
  · by_cases hh : extent r+25 ≤ n
    · have := h.positive hh
      omega
    omega
  have hs : 2 ≤ (region n (extent r)).card := by rw [width]; omega
  have ht : ∀ x y : BitString n, G (List.ofFn x) = G (List.ofFn y) →
      slice (indicator G tag n ∘ G) n x = slice (indicator G tag n ∘ G) n y :=
    fun _ _ he => congrArg (indicator G tag n) he
  have hu := Observer.decoded (G := fun u : BitString n => G (List.ofFn u)) ht
    (rich h.decodes) (retains h.decodes) hs
  rw [width] at hu
  exact hu

theorem fixed_tag (h : Separates G tag n) : charge (n-extent r) k ≤ cost G n := by
  have := inequality h
  unfold charge
  omega

def bit (f : Word → Bool) (x : Word) : BitString 1 := fun _ => f x

theorem bit_cost (f : Word → Bool) (n : ℕ) :
    cost (bit f) n = Centered.excess (Master.language f) n := by
  rw [Centered.excess_eq,slice_eq]
  rfl

theorem single_bit (h : Decodes f n e (Locks.code tag)) :
    charge (n-extent r) 1 ≤ Centered.excess (Master.language f) n := by
  rw [←bit_cost]
  apply fixed_tag (tag := tag)
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy he
  rw [←h x hx,←h y hy,show f _ = f _ from congrFun he 0]

theorem sat_charge (n : ℕ) : charge n 1 ≤ Centered.excess Prefix.sat.language n := by
  let f (w : Word) := decide (w ∈ Prefix.sat.language)
  have he : Master.language f = Prefix.sat.language := Set.ext fun x => by
    change f x = true ↔ x ∈ Prefix.sat.language
    simp [f]
  let tag : BitString 0 := fun _ => false
  have h : Decodes f n false (Locks.code tag) := by
    intro x _
    simp [f]
  simpa [extent,he] using single_bit h

theorem sat_gates (n : ℕ) :
    2*n+n/125-311 ≤ complexity interpretation (single (Prefix.sat.language.slice n)) := by
  rw [←Centered.excess_eq]
  apply le_trans _ (sat_charge n)
  unfold charge
  omega

end QGCT.Consistency.Signals
