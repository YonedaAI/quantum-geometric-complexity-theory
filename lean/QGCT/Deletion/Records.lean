module

public import QGCT.Deletion.Coverage
public import QGCT.Deletion.Screen

/-!
# Kernel certificates for partial tables of observed answers
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

abbrev Entry := Word × Bool
abbrev Row := Entry × Entry × Entry

def valid (x y z : Word) : Bool :=
  (decide (y = x ∧ z = x) && thin x) || splits x y z

theorem valid_iff (x y z : Word) : valid x y z = true ↔ Valid x y z := by
  simp only [valid, Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    thin_iff,splits_iff,and_assoc,Valid]

def acceptsRow (seen : List Entry) (r : Row) : Bool :=
  let ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩⟩ := r
  (hasEmpty x && decide (y = x ∧ z = x) && !a) ||
    (decide ((y,b) ∈ seen ∧ (z,c) ∈ seen) && valid x y z && !(conflict x y z a b c))

/-- A clause containing no literals gives a direct rejection. Other rows need both child answers. -/
def accepts (R : List Row) : Bool := R.all (acceptsRow (R.map Prod.fst))

def Accurate (e : Entry) := e.1 ∈ sat.language ↔ e.2 = true

theorem accepts_correct {R : List Row} (h : accepts R = true)
    {e : Entry} (he : e ∈ R.map Prod.fst) : Accurate e := by
  obtain ⟨⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩⟩,hr,heq⟩ := List.mem_map.mp he
  have hs := List.all_eq_true.mp h _ hr
  simp only [acceptsRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,valid_iff,hasEmpty_iff] at hs
  rw [←heq]
  change x ∈ sat.language ↔ a = true
  rcases hs with ⟨⟨hc,_⟩,hn⟩|⟨⟨⟨hy,hz⟩,hv⟩,hn⟩
  · exact iff_of_false hc.no (by simpa using hn)
  have hc : ¬ conflict x y z a b c = true := by simpa using hn
  simp only [conflict,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    thin_iff,splits_iff] at hc
  rcases hv with ⟨rfl,rfl,ht⟩|hp
  · exact ht.correct.trans (not_not.mp (fun he => hc (Or.inl ⟨⟨⟨rfl,rfl⟩,ht⟩,he⟩))).symm
  have hl := accepts_correct h hy
  have hr := accepts_correct h hz
  have ha : a = true ↔ b = true ∨ c = true :=
    not_not.mp (fun he => hc (Or.inr ⟨hp,he⟩))
  exact (hp.correct.trans (or_congr hl hr)).trans ha.symm
termination_by e.1.length
decreasing_by
  · rw [←heq]
    exact hp.1.length
  rw [←heq]
  exact hp.2.1.length
end QGCT.Deletion
