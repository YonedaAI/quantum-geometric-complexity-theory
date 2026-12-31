module

public import QGCT.Quantum.RidgePack
public import QGCT.Quantum.CrestInstall

/-!
# Disjoint local restrictions exposing two-input tests
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {x y z : BitString n} {g h u : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {H : Finset (Fin C.size)} {S T : Finset (Fin n)} {H' : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

/-- The new frame has only lost edges. The two retained labels stay active,
the protected gates keep their forms, and the disabled gates are constant. -/
structure Scene (D E : Frame C A π) (R : Finset (Fin n)) (J H : Finset (Fin C.size)) :
    Prop where
  active : R ⊆ E.active
  live : E.live = D.live
  output : E.out = D.out
  cost : ∀ w, E.expense w ≤ D.expense w
  uses : ∀ w, E.readers w ⊆ D.readers w
  same : ∀ g ∈ J, E.form g = D.form g
  killed : ∀ g ∈ H, (E.form g).deps = ∅

lemma Scene.mono (a : D.Scene E R J H) (hr : R' ⊆ R) (hj : J' ⊆ J) (hh : H' ⊆ H) :
    D.Scene E R' J' H' :=
  ⟨hr.trans a.active,a.live,a.output,a.cost,a.uses,fun _ h => a.same _ (hj h),
    fun _ h => a.killed _ (hh h)⟩

lemma Scene.copies (a : D.Scene E R J H) (hg : g ∈ J) (hp : D.Pair g b p w) :
    E.Pair g b p w := by unfold Pair;rw [a.same _ hg];exact hp

lemma Scene.charge (a : D.Scene E R J H) (hg : g ∈ J) (hm : g ∈ D.mass) :
    g ∈ E.mass := by
  refine mem_filter.mpr ⟨a.live.symm ▸ D.mass_live hm,?_⟩
  rw [a.same _ hg]
  exact (mem_filter.mp hm).2

lemma Scene.removed (a : D.Scene E R J H) (hg : g ∈ H) : g ∉ E.readers p := by
  intro he
  have := (mem_filter.mp he).2
  rw [a.killed _ hg] at this
  exact notMem_empty _ this

/-- A light replacement using at most one of the newly assigned bits. -/
def Discount (D : Frame C A π) (P : ℕ) (X : Finset (Fin n)) (z : BitString n)
    (H : Finset (Fin C.size)) (g : Fin C.size) :=
  ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form g).deps ∧
    (g ∈ H → f.deps = ∅) ∧ ∃ R ⊆ A \ D.active, R.card ≤ 12*P ∧ ∃ Q ⊆ X, Q.card ≤ 1 ∧
      ∀ x, π x → Fixed x D.z R → Fixed x z Q → f.eval (traceAt C x) = sig C g x

lemma Discount.expand (a : D.Discount P X z H g) (hx : X ⊆ S) (he : Fixed y z X)
    (hh : g ∈ H' → g ∈ H) : D.Discount P S y H' g := by
  obtain ⟨f,hf,hd,h,R,hR,hr,Q,hQ,hq,hv⟩ := a
  exact ⟨f,hf,hd,fun u => h (hh u),R,hR,hr,Q,hQ.trans hx,hq,fun x px hp h =>
    hv x px hp (fun i hi => (h _ hi).trans (he i (hQ hi)))⟩

/-- Each assigned input pays three charged gates. After those restrictions,
one more gate per input can be recovered by simultaneous projection. -/
structure Probe (D : Frame C A π) (k P : ℕ) (T : Finset (Fin n)) where
  assigned : Finset (Fin n)
  kept : Finset (Fin n)
  paid : Finset (Fin C.size)
  reserve : Finset (Fin C.size)
  disable : Finset (Fin C.size)
  bits : BitString n
  label : Fin n → Fin n
  gate : Fin n → Fin C.size
  active : assigned ∪ kept ⊆ D.active
  apart : Disjoint assigned kept
  clear : Disjoint paid reserve
  kills : disable ⊆ paid
  charge : paid ⊆ D.mass
  retain : T ∪ T.image label ⊆ kept
  bolts : T.image gate ⊆ reserve
  spare : kept.card ≤ 2*T.card
  fee : reserve.card ≤ 4*T.card
  price : assigned.card = T.card
  gain : paid.card = 3*T.card
  edits : ∀ g ∈ paid, D.Discount P assigned bits disable g
  later : ∀ E, D.Scene E kept reserve disable → E.Interlocks k 9 label gate T

end QGCT.Quantum.Residual.Frame
