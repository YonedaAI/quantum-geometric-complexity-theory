module

public import QGCT.Consistency.Ratio

/-!
# Matching positive and negative instances on every prefix

At a length below the gate threshold, any one-bit report has a
collision of opposite labels separately within each tag class.
The argument makes no correctness or uniformity assumptions
outside that single length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r} {t : ℕ}

theorem both (tag : BitString r) (hm : extent r+25 ≤ n) :
    (∃ x : Word, (Locks.code tag ++ x).length = n ∧ Locks.code tag ++ x ∈ Prefix.sat.language) ∧
    (∃ y : Word, (Locks.code tag ++ y).length = n ∧ Locks.code tag ++ y ∉ Prefix.sat.language) := by
  obtain ⟨x,hx,hg⟩ := Window.blank (m := n-extent r) (by omega)
  refine ⟨⟨x,by rw [List.length_append,Locks.code_size,hx]; omega,?_⟩,
    ⟨Relay.blank (n-extent r),?_,?_⟩⟩
  · exact (pinned tag hg (q := True) (by simp) (fun _ => ⟨dark,fun _ _ => trivial⟩)).mpr trivial
  · simp [Locks.code_size,Relay.blank]
    omega
  intro hy
  apply Relay.blank_no (m := n-extent r) (by omega)
  rw [semantics,Locks.code,Relay.read_prefix] at hy
  obtain ⟨τ,hτ⟩ := hy
  exact (semantics _).mpr ⟨τ,(Bool.and_eq_true _ _ |>.mp
    ((CNF.eval_append _ _ _).symm ▸ hτ)).2⟩

theorem mixed (hf : Centered.excess (Master.language f) n < floor (n-extent r))
    (tag : BitString r) : Matched f tag n := by
  have hm : extent r+25 ≤ n := by unfold floor at hf; omega
  obtain ⟨⟨x,hx,hp⟩,⟨y,hy,hn⟩⟩ := both tag hm
  by_contra he
  apply hf.not_ge
  apply fixed_tag (tag := tag) (e := f (Locks.code tag ++ y))
  intro z hz
  constructor
  · intro hh
    by_contra hu
    have hxz : f (Locks.code tag ++ x) ≠ f (Locks.code tag ++ z) :=
      fun h => he ⟨x,z,hx,hz,hp,hu,h⟩
    have hxy : f (Locks.code tag ++ x) ≠ f (Locks.code tag ++ y) :=
      fun h => he ⟨x,y,hx,hy,hp,hn,h⟩
    exact hh ((show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ hxz hxy)
  exact fun h h' => he ⟨z,y,hz,hy,h,hn,h'⟩

theorem cloud (hr : 1 ≤ r) (hf : Centered.excess (Master.language f) n < floor (n-extent r)) :
    Nonempty (Relay.Cloud f n (2^(r-1))) := by
  apply pigeonhole (A := univ) (fun tag _ => mixed hf tag) _ (Nat.two_pow_pos _)
  rw [card_univ,BitString.card,mul_comm,←pow_succ,Nat.sub_add_cancel hr]

theorem alternative (hr : 1 ≤ r) (ha : AssistedAt f n t) :
    floor (n-extent r) ≤ Centered.excess (Master.language f) n ∨ 2^(r-1) ≤ 36*t^2 := by
  by_cases h : floor (n-extent r) ≤ Centered.excess (Master.language f) n
  · exact Or.inl h
  obtain ⟨C⟩ := cloud hr (lt_of_not_ge h)
  obtain ⟨Z,hZ,D,ht,hd⟩ := ha (f C.base)
  exact Or.inr ((C.energy D hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))

theorem assisted (ha : AssistedAt f n t) :
    floor (n-extent (pins t)) ≤ Centered.excess (Master.language f) n :=
  (alternative (by unfold pins; omega : 1 ≤ pins t) ha).resolve_right (beyond t).not_ge

end QGCT.Consistency.Fragment
