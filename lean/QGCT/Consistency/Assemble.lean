module

public import QGCT.Consistency.Align

/-!
# Long gaps and arbitrary surrounding words

Two one-variable tests can be joined when the distance is at
least twenty-five. A shorter distance uses one of the checked
two-variable words. All remaining intervals are neutral.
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


variable {R : Marks}

theorem join (h : Trigger x i 0 false) (g : Trigger y j 0 e) (hd : 0 < d)
    (he : i+d = x.length+j) : Trigger (x ++ y) i d e := by
  rw [Trigger,ite_eq_left rfl] at h g
  rw [Trigger,ite_eq_right hd.ne',he]
  refine ⟨true,h.1.before g.1.2.1,g.1.after h.1.2.1,?_⟩
  have he₁ : bit (x ++ y) i = false := by
    rw [←h.2,bit,bit,List.getElem?_append_left h.1.1]
  have he₂ : bit (x ++ y) (x.length+j) = e := by
    rw [←g.2,bit,bit,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp [he₁,he₂]

theorem assemble (hi : i ∉ R.sites) (hj : i+d ∉ R.sites) (hm : 15 ≤ i) (e : Bool) :
    Nonempty (Placement R i d e) := by
  by_cases hd : d ≤ 24
  · exact placed hd hi hj hm e
  obtain ⟨X⟩ := placed (R := R) (d := 0) (by decide) hi hi hm false
  obtain ⟨Y⟩ := placed (R := R) (d := 0) (by decide) hj hj (by omega) e
  have ha := X.site
  have hb := Y.site
  have hc := X.right
  have hu := Y.left
  have hv := Y.right
  obtain ⟨z,hz,hg,h⟩ := neutral X.stop Y.start (by omega)
  have he : X.pos+(X.x ++ z).length = Y.pos := by rw [List.length_append]; omega
  have hf : X.pos+(X.x ++ z ++ Y.x).length = Y.pos + Y.x.length := by
    rw [List.length_append]
    omega
  refine ⟨X.x ++ z ++ Y.x,X.pos,X.offset,X.site,X.left,?_,X.start,?_,?_,?_⟩
  · omega
  · rw [hf]
    exact Y.stop
  · exact (X.fits.append hg rfl).append Y.fits he
  exact join (X.trigger.before h) Y.trigger (by omega) (by omega)

theorem spans (hp : Starts R p) (hq : Stops R q) (hi : i ∉ R.sites) (hj : i+d ∉ R.sites)
    (hm : p+15 ≤ i) (hn : i+d+17 ≤ q) (e : Bool) :
    ∃ x : Word, p+x.length = q ∧ Matches R p x ∧ Trigger x (i-p) d e := by
  obtain ⟨X⟩ := assemble hi hj (by omega) e
  have ha := X.site
  have hb := X.left
  have hc := X.right
  obtain ⟨x,hx,hxm,hu⟩ := neutral hp X.start (by omega)
  obtain ⟨y,hy,hym,hv⟩ := neutral X.stop hq (by omega)
  have hg : p+(x ++ X.x).length = X.pos+X.x.length := by rw [List.length_append]; omega
  refine ⟨x ++ X.x ++ y,?_,(hxm.append X.fits hx).append hym hg,?_⟩
  · rw [List.length_append]
    omega
  rw [show i-p = x.length+X.offset by omega]
  exact (X.trigger.after hu).before hv

end QGCT.Consistency.Fragment
