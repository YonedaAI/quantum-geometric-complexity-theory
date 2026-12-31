module

public import QGCT.Consistency.Addresses

/-!
# Survival under every separated partial assignment

A fixed prefix determines an orientation in which the answer
agrees with all the checked fragments. Each remaining pair then
has jointly sensitive points of both parities, simultaneously for
every assignment of the removed input bits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix QGCT.Deletion QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


def slice (f : Word → Bool) (n : ℕ) : BooleanFunction n := fun u => f (List.ofFn u)

def Tracks (f : Word → Bool) (n : ℕ) (z : Word) (e : Bool) :=
  ∀ (x : Word) (a : Bool), z.length+x.length = n → Value x a → f (z ++ x) = (a ^^ e)

theorem fire (ht : Tracks f n z e) (hu : List.ofFn u = z ++ x)
    (hv : setBits B w u = u) (hl : l ∉ B) (hp : z.length ≤ l.val)
    (hx : Active x (l.val-z.length) a) :
    Pruning.Active (slice f n ∘ setBits B w) l u := by
  refine ⟨Function.update u l (!(u l)),⟨by simp,fun i hi => (Function.update_of_ne hi _ _).symm⟩,?_⟩
  have hn := congrArg List.length hu
  rw [List.length_ofFn,List.length_append] at hn
  have hy := ht _ _ (by rw [turn,List.length_set]; omega : z.length +
    (turn x (l.val-z.length)).length = n) hx.2.2
  simp only [Function.comp_apply,hv,assign_update hv hl,slice,updated,hu,
    List.set_append_right _ _ hp]
  rw [ht _ _ hn.symm hx.2.1]
  rw [turn,bit_value hu hp] at hy
  rw [hy]
  cases a <;> cases e <;> decide

theorem survive_pair (ht : Tracks f n z e) (hb : B ⊆ segment n z.length)
    (hs : Spread 55 B) (w : BitString n) (hl : l ∈ segment n z.length \ B)
    (hh : h ∈ segment n z.length \ B) (hlh : l < h) :
    Cross (slice f n ∘ setBits B w) l h := by
  intro b
  obtain ⟨hp,hq⟩ := room hb hs w
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  obtain ⟨hh,hh'⟩ := mem_sdiff.mp hh
  have h₁ := (mem_filter.mp hl).2.1
  have h₂ := (mem_filter.mp hh).2.2
  let d := h.val-l.val
  have hd : d ≠ 0 := by unfold d; omega
  have hg : l.val+d = h.val := by unfold d; omega
  have hn (j : Fin n) (hj : j ∉ B) : j.val ∉ (marks hs w).sites := by
    intro hy
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    exact hj ((Fin.ext he) ▸ hi)
  obtain ⟨x,hx,hc,hx'⟩ := spans (i := l.val) (d := d) hp hq (hn _ hl')
    (by rw [hg]; exact hn _ hh') h₁ (by omega) b
  obtain ⟨u,hu⟩ := encode (show (z ++ x).length = n by rw [List.length_append,hx])
  rw [Trigger,ite_eq_right hd,show l.val-z.length+d = h.val-z.length by omega] at hx'
  obtain ⟨a,ha,hb',he⟩ := hx'
  have hv := marks_fit hb hs hu hc
  refine ⟨u,fire ht hu hv hl' (by omega) ha,fire ht hu hv hh' (by omega) hb',?_⟩
  rwa [bit_value hu (l := l) (by omega),bit_value hu (l := h) (by omega)] at he

theorem survives (ht : Tracks f n z e) : Survives (slice f n) (segment n z.length) 55 := by
  intro B hb hs w i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact survive_pair ht hb hs w hi hj h
  exact (survive_pair ht hb hs w hj hi h).swap

end QGCT.Consistency.Fragment
