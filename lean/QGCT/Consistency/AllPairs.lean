module

public import QGCT.Consistency.Prescribed

/-!
# Unrestricted gates on any one fixed pin prefix

The four-corner condition and the surviving parity condition
now hold on the same interval with no separate guard. Apply the
multi-output bound at spacing eleven.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {tag : BitString r}

theorem active (ht : Decodes f n e (Locks.code tag)) (hu : List.ofFn u = Locks.code tag ++ x)
    (hp : (Locks.code tag).length ≤ l.val) (hx : Move x (l.val-(Locks.code tag).length) a) :
    Pruning.Active (slice f n) l u := by
  have hz : setBits ∅ u = id := by ext; simp [setBits]
  have hh := fire ht hu (w := u) (B := ∅) (by rw [hz]; rfl) (notMem_empty _) hp hx
  rwa [hz,Function.comp_id] at hh

theorem free (ht : Decodes f n e (Locks.code tag))
    (hl : l ∈ segment n (Locks.code tag).length)
    (hh : h ∈ segment n (Locks.code tag).length) (hlh : l < h) :
    Free (slice f n) l h := by
  intro a b
  have h₁ := (mem_filter.mp hl).2.1
  have h₂ := (mem_filter.mp hh).2.2
  let d := h.val-l.val
  have hd : d ≠ 0 := by unfold d; omega
  obtain ⟨x,hx,hg,he⟩ := all_bits (q := n) hd h₁ (by unfold d; omega) a b
  obtain ⟨u,hu⟩ := encode (show (Locks.code tag ++ x).length = n by
    rw [List.length_append,hx])
  rw [Fire,ite_eq_right hd,show l.val-(Locks.code tag).length+d =
    h.val-(Locks.code tag).length by unfold d; omega] at hg
  obtain ⟨_,hl,hh,hf⟩ := hg
  rw [bit_value hu (l := l) (by omega)] at he
  rw [bit_value hu (l := l) (by omega),bit_value hu (l := h) (by omega),he] at hf
  exact ⟨u,active ht hu (by omega) hl,active ht hu (by omega) hh,he,
    (show ∀ a x b : Bool, (a ^^ x) = (a ^^ b) → x = b by decide) _ _ _ hf⟩

theorem rich (ht : Decodes f n e (Locks.code tag)) :
    Rich (slice f n) (segment n (Locks.code tag).length) := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact free ht hi hj h
  exact (free ht hj hi h).swap

theorem ratio {G : Word → BitString k} (h : Signals.Separates G tag n) :
    75*(n-extent r-35) ≤ 37*Signals.cost G n + 75*k := by
  by_cases hn : extent r+37 ≤ n
  swap
  · by_cases hh : extent r+25 ≤ n
    · have := h.positive hh
      omega
    omega
  have hs : 2 ≤ (segment n (Locks.code tag).length).card := by
    rw [length,Locks.code_size]
    omega
  have ht : ∀ x y : BitString n, G (List.ofFn x) = G (List.ofFn y) →
      slice (Signals.indicator G tag n ∘ G) n x = slice (Signals.indicator G tag n ∘ G) n y :=
    fun _ _ he => congrArg (Signals.indicator G tag n) he
  have hu := Observer.decoded (G := fun u : BitString n => G (List.ofFn u)) ht
    (rich h.decodes) (survives h.decodes) hs
  rw [length,Locks.code_size] at hu
  exact hu

end QGCT.Consistency.LocalBits
