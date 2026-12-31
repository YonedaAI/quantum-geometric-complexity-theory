module

public import QGCT.Gap.FullCuts

/-!
# The first merger forces its complementary merger

Let g be the first merger of primaries u and v. When v forces g,
flipping u must be seen by a second reader. Take the earliest of
the remaining readers of u or v. Unless it reads both, its other
operand has access to those two bits only through g. Its output
then agrees with its primary on every row, violating minimality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h : Node n}
  {u v f : Bit n} {s : Bool}

namespace Critical

variable (c : Critical I D f)
include c

theorem second_changes (hu : u ∈ I) (hv : v ∈ I) (hg : g ∈ D)
    (hp : Pair g s u v) {x : BitString n} (hx : v x = s) :
    ∃ b ∈ D, b ≠ g ∧ ∃ w, Pair b (!s) u w ∧ b.out x = u x := by
  have hne := c.different hg hp
  obtain ⟨y,hy,hh⟩ := c.independent.toggle hu x
  obtain ⟨b,hb,hr,he⟩ := c.reader_changes hu hy hh
  have hvg : v y = s := (hh _ hv hne.symm).symm.trans hx
  have hbg : b ≠ g := by
    rintro rfl
    exact he (by simp [hp.2,join,hx,hvg])
  obtain ⟨w,hw⟩ := c.opposite hu hg hp hb hr hbg
  refine ⟨b,hb,hbg,w,hw,?_⟩
  by_cases ht : u x = !s
  · simp [hw.2,join,ht]
  have hy' : u y = !s := (Branch.complement_eq hy).trans (Branch.complement_eq ht).symm
  have hout : b.out y = !s := by simp [hw.2,join,hy']
  rw [hout] at he
  exact (Branch.complement_eq he.symm).trans (Branch.complement_eq (Ne.symm ht)).symm

theorem later_exists (hu : u ∈ I) (hv : v ∈ I) (hg : g ∈ D) (hp : Pair g s u v) :
    (Later D g u v).Nonempty := by
  obtain ⟨x,hx⟩ := c.independent (fun _ => s)
  obtain ⟨b,hb,hbg,_,hw,_⟩ := c.second_changes hu hv hg hp (hx _ hv)
  exact ⟨b,mem_filter.mpr ⟨hb,hbg,Or.inl hw.left⟩⟩

theorem second_same (hu : u ∈ I) (hv : v ∈ I) (hg : g ∈ D) (hp : Pair g s u v)
    (hh : h ∈ D) (hr : u ∈ h.args) (hne : h ≠ g)
    (he : ∀ w ∈ h.args, w ∈ Span I (D \ Later D g u v)) : Pair h (!s) u v := by
  obtain ⟨w,hw⟩ := c.opposite hu hg hp hh hr hne
  have hwu := (c.different hh hw).symm
  by_cases hwv : w = v
  · rwa [← hwv]
  have hsame : h.out = u := by
    funext z
    by_cases hz : u z = !s
    · simp [hw.2,join,hz]
    have hz' : u z = s := by simpa using Branch.complement_eq (Ne.symm hz)
    obtain ⟨x,hx,hv',ha⟩ := c.independent.set_pair hu hv (c.different hg hp) s s z
    have heq : g.out x = g.out z := by simp [hp.2,join,hx,hz']
    have hw' := before_later (he w hw.right) hwu hwv ha heq
    obtain ⟨b,hb,_,t,ht,ho⟩ := c.second_changes hu hv hg hp hv'
    have hh' := c.unique_pair hu hh hb hw ht
    subst b
    have hh'' : h.out x = h.out z := by simp [hw.2,join,hx,hz',hw']
    exact hh''.symm.trans (ho.trans (hx.trans hz'.symm))
  exact (c.new hh (by rw [hsame]; exact hr)).elim

theorem companion (hu : u ∈ I) (hv : v ∈ I) (hg : g ∈ D) (hp : Pair g s u v) :
    ∃ h ∈ D, h ≠ g ∧ Pair h (!s) u v := by
  obtain ⟨b,hb,he⟩ := c.first (c.later_exists hu hv hg hp) (filter_subset _ _)
  obtain ⟨hb,hbg,hr⟩ := mem_filter.mp hb
  refine ⟨b,hb,hbg,?_⟩
  rcases hr with hr | hr
  · exact c.second_same hu hv hg hp hb hr hbg he
  rw [later_comm] at he
  exact (c.second_same hv hu hg hp.swap hb hr hbg he).swap

end Critical

end QGCT.Gap.Slices.Full
