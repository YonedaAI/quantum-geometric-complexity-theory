module

public import QGCT.Consistency.Positioned

/-!
# Joining long gaps with no restriction on the ambient assignment

When the two coordinates are at least sixteen positions apart,
take a short right margin at the first one and a short left
margin at the second one. Their prescribed bit values have the
required parity. The interior gap then has length at least eight.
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


variable {R : Pattern}

theorem join (h : Fire x i 0 a) (g : Fire y j 0 b) (hd : 0 < d)
    (he : i+d = x.length+j) : Fire (x ++ y) i d (a ^^ b) ∧ bit (x ++ y) i = a := by
  rw [Fire,ite_eq_left rfl] at h g
  rw [Fire,ite_eq_right hd.ne',he]
  have h₁ : bit (x ++ y) i = a := by
    rw [←h.2,bit,bit,List.getElem?_append_left h.1.1]
  have h₂ : bit (x ++ y) (x.length+j) = b := by
    rw [←g.2,bit,bit,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact ⟨⟨true,h.1.before g.1.2.1,g.1.after h.1.2.1,by rw [h₁,h₂]⟩,h₁⟩

theorem position (hi : i ∉ R.sites) (hj : i+d ∉ R.sites) (hm : 12 ≤ i) (e : Bool) :
    Nonempty (Position R i d e) := by
  by_cases hd : d ≤ 15
  · exact ⟨(placed hd hi hj hm e).choose⟩
  obtain ⟨X,hx⟩ := placed (R := R) (d := 0) (by decide) hi hi hm (!e)
  obtain ⟨Y,hy⟩ := placed (R := R) (d := 0) (by decide) hj hj (by omega) true
  have ha := X.site
  have hb := Y.site
  have hc := (hx rfl).1
  have hu := (hy rfl).2 rfl
  have hv := (hy rfl).1
  obtain ⟨z,hz,hg,h⟩ := fill X.stop Y.start (by omega)
  have he : X.pos+(X.x ++ z).length = Y.pos := by rw [List.length_append]; omega
  have hf : X.pos+(X.x ++ z ++ Y.x).length = Y.pos + Y.x.length := by
    rw [List.length_append]
    omega
  refine ⟨X.x ++ z ++ Y.x,X.pos,X.offset,X.site,X.left,?_,X.start,?_,?_,?_⟩
  · omega
  · rw [hf]
    exact Y.stop
  · exact (X.fits.append hg rfl).append Y.fits he
  simpa using (join (d := d) (X.fire.before h) Y.fire (by omega) (by omega)).1

theorem spans (hp : Begins R p) (hq : Ends R q) (hi : i ∉ R.sites) (hj : i+d ∉ R.sites)
    (hm : p+17 ≤ i) (hn : i+d+19 ≤ q) (e : Bool) :
    ∃ x : Word, p+x.length = q ∧ AgreesAt R p x ∧ Fire x (i-p) d e := by
  obtain ⟨X⟩ := position hi hj (by omega) e
  have ha := X.site
  have hb := X.left
  have hc := X.right
  obtain ⟨x,hx,hxm,hu⟩ := fill hp X.start (by omega)
  obtain ⟨y,hy,hym,hv⟩ := fill X.stop hq (by omega)
  have hg : p+(x ++ X.x).length = X.pos+X.x.length := by rw [List.length_append]; omega
  refine ⟨x ++ X.x ++ y,?_,(hxm.append X.fits hx).append hym hg,?_⟩
  · rw [List.length_append]
    omega
  rw [show i-p = x.length+X.offset by omega]
  exact (X.fire.after hu).before hv

end QGCT.Consistency.LocalBits
