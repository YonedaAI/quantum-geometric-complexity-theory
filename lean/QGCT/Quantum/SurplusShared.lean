module

public import QGCT.Quantum.SurplusSeparate

/-!
# Six roles at a shared reader

The shared reader g has successor h. The two other readers r and
s have successors p and q. Only p and q may coincide. With the
two variables set to the neutral value for g, all six roles are
paid and the four gates g,h,r,s are forced to this same value.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

structure Joint (A : Finset (Gain C E)) (i j : Fin n) (g r s h p q : Fin C.size) :
    Prop extends Rigid A where
  a : Label A i
  d : Label A j
  ne : i ≠ j
  eg : Reads C i g
  dg : Reads C j g
  er : Reads C i r
  ds : Reads C j s
  gr : g ≠ r
  gs : g ≠ s
  gh : Feeds C g h
  rp : Feeds C r p
  sq : Feeds C s q

namespace Joint

variable (u : Joint A i j g r s h p q)
include u

lemma swap : Joint A j i g s r h q p :=
  ⟨u.toRigid,u.d,u.a,u.ne.symm,u.dg,u.eg,u.ds,u.er,u.gs,u.gr,u.gh,u.sq,u.rp⟩

lemma rs : r ≠ s := u.distinct u.a u.d u.ne u.eg u.dg u.er u.ds u.gr u.gs

lemma hr : h ≠ r := fun he => u.no_direct u.a u.eg u.gh (he.symm ▸ u.er)
lemma gp : g ≠ p := fun he => u.no_direct u.a u.er u.rp (he ▸ u.eg)
lemma hp : h ≠ p := fun he => u.no_common u.a u.eg u.er u.gr u.gh (he.symm ▸ u.rp)

lemma bg : bit C g ≠ bit C r := u.different u.a u.eg u.er u.gr
lemma br : bit C r = !bit C g := by have := u.bg;grind
lemma bh : bit C h = !bit C g := by have := u.opposite u.a u.eg u.gh;grind
lemma bp : bit C p = bit C g := by have := u.opposite u.a u.er u.rp;have := u.br;grind
lemma ps : p ≠ s := fun e => u.swap.bg (u.bp.symm.trans (congrArg _ e))

lemma og : OpenGate A g := u.a.open1 u.eg
lemma or' : OpenGate A r := u.a.open1 u.er
lemma oh : OpenGate A h := u.a.open2 u.eg u.gh
lemma op : OpenGate A p := u.a.open2 u.er u.rp

lemma gate : Pair C g (.input i) (.input j) :=
  u.og.binary.both u.eg u.dg (fun e => u.ne (Wire.input.inj e))

lemma fixed_g : Fixed C i j (!bit C g) (.gate g) (!bit C g) :=
  (Fixed.first _ _ _ _).both (Fixed.second _ _ _ _) u.gate

lemma fixed_h : Fixed C i j (!bit C g) (.gate h) (!bit C g) :=
  u.fixed_g.force u.oh.binary u.gh u.bh.symm

lemma fixed_r : Fixed C i j (!bit C g) (.gate r) (!bit C g) :=
  (Fixed.first _ _ _ _).force u.or'.binary u.er u.br.symm

lemma fixed_s : Fixed C i j (!bit C g) (.gate s) (!bit C g) :=
  (Fixed.second _ _ _ _).force u.swap.or'.binary u.ds u.swap.br.symm

lemma next_p {k} (h : Fixed C i j (!bit C g) (.gate k) (!bit C g))
    (hk : k ≠ r) (e : Feeds C k p) :
    Fixed C i j (!bit C g) (.gate p) (!bit C g) :=
  h.both u.fixed_r (u.op.binary.both e u.rp (fun h => hk (Wire.gate.inj h)))

lemma next_q {k} (h : Fixed C i j (!bit C g) (.gate k) (!bit C g))
    (hk : k ≠ s) (e : Feeds C k q) :
    Fixed C i j (!bit C g) (.gate q) (!bit C g) :=
  h.both u.fixed_s (u.swap.op.binary.both e u.sq (fun h => hk (Wire.gate.inj h)))

lemma hits : ({g,r,s,h,p,q} : Finset (Fin C.size)) ⊆ ready A i j (!bit C g) :=
  insert_subset ((Fixed.first _ _ _ _).ready u.og u.eg) <|
  insert_subset ((Fixed.first _ _ _ _).ready u.or' u.er) <|
  insert_subset ((Fixed.second _ _ _ _).ready u.swap.or' u.ds) <|
  insert_subset (u.fixed_g.ready u.oh u.gh) <|
  insert_subset (u.fixed_r.ready u.op u.rp) <|
  singleton_subset_iff.mpr (u.fixed_s.ready u.swap.op u.sq)

lemma size : ({g,r,s,h,p,q} : Finset (Fin C.size)).card =
    4+({p,q} : Finset (Fin C.size)).card := by
  rw [card_insert_of_notMem (by simp [u.gr,u.gs,(before u.gh).ne,u.gp,u.swap.gp]),
    card_insert_of_notMem (by simp [u.rs,u.hr.symm,(before u.rp).ne,u.swap.ps.symm]),
    card_insert_of_notMem (by simp [u.swap.hr.symm,u.ps.symm,(before u.sq).ne]),
    card_insert_of_notMem (by simp [u.hp,u.swap.hp])]
  omega

end Joint

end QGCT.Quantum.Surplus
