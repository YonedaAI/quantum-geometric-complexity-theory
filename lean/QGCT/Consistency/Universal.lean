module

public import QGCT.Consistency.Rigid

/-!
# One orientation and a simultaneous choice of good tags

At all sufficiently long lengths, every negative word has the
same bit. Away from at most 36 times the squared query count many
tags, this one orientation reads SAT correctly on the entire prefix
class. Short fresh tags preserve any suffix avoiding their names.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

variable {t : ℕ}

theorem examples (f : Word → Bool) (hm : extent r + 16*r.size + 331 ≤ m) :
    Populated m r ∧ ∃ e, Dark f m e := by
  obtain ⟨d,p,hs⟩ := Frame.every_length (show 315 ≤ m-extent r by omega)
  have hd := hs.dense
  have he := hs.placed
  have hr : r.size+3 ≤ d := by omega
  have hl : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  let i : Name d := ⟨0,by omega⟩
  let j : Name d := ⟨1,hl⟩
  have h (u : BitString r) (l : Name d) :
      (code u ++ entry top p i l).length = m ∧
      (code u ++ entry top p i l ∈ Prefix.sat.language ↔ i ≠ l) := by
    rw [show code u ++ entry top p i l = entry (code u ++ top) p i l by
      simp [entry,List.append_assoc]]
    exact ⟨by rw [span_locked]; omega,compared u hr p i l⟩
  have hx := h (fun _ => false) i
  exact ⟨fun u => ⟨_,(h u j).1,(h u j).2.mpr (by simp [i,j])⟩,
    _,_,hx.1,fun ha => hx.2.mp ha rfl,rfl⟩

def Decodes (f : Word → Bool) (m : ℕ) (e : Bool) (z : Word) :=
  ∀ x : Word, (z ++ x).length = m → (f (z ++ x) ≠ e ↔ z ++ x ∈ Prefix.sat.language)

theorem universal (ha : AssistedAt f m t) (hm : extent r + 16*r.size + 331 ≤ m)
    (ht : 72*t^2 < 2^r) :
    ∃ e : Bool, (∀ y : Word, y.length = m → y ∉ Prefix.sat.language → f y = e) ∧
      ∃ E : Finset (BitString r), E.card ≤ 36*t^2 ∧
        ∀ u ∉ E, Decodes f m e (code u) := by
  obtain ⟨hp,e,hd⟩ := examples f hm
  exact ⟨e,rigidity ha hp ht hd⟩

theorem fresh_suffix (ha : AssistedAt f m t) (hm : extent r + 16*r.size + 331 ≤ m)
    (ht : 72*t^2 < 2^r) :
    ∃ e : Bool, ∃ E : Finset (BitString r), E.card ≤ 36*t^2 ∧
      ∀ u ∉ E, ∀ x : Word, x.length = m-extent r → (∀ a : Fin r, slot a ∉ (formula x).vars) →
        (f (code u ++ x) ≠ e ↔ x ∈ Prefix.sat.language) := by
  obtain ⟨e,_,E,he,hg⟩ := universal ha hm ht
  refine ⟨e,E,he,?_⟩
  intro u hu x hx h
  exact (hg u hu x (by rw [List.length_append,code_size]; omega)).trans (sat u h)

theorem forced (ha : AssistedAt f m t) (hm : allowance t ≤ m) :
    ∃ e : Bool, (∀ y : Word, y.length = m → y ∉ Prefix.sat.language → f y = e) ∧
      ∃ E : Finset (BitString (pins t)), E.card ≤ 36*t^2 ∧
        ∀ u ∉ E, Decodes f m e (code u) := by
  apply universal ha hm
  have hh := Nat.mul_lt_mul_of_pos_left (beyond t) (by decide : 0 < 2)
  rwa [← mul_assoc,show 2*36 = 72 by decide,mul_comm 2,← pow_succ,
    Nat.sub_add_cancel (by unfold pins; omega : 1 ≤ pins t)] at hh


end Locks

end QGCT.Consistency
