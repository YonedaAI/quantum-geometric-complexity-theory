module

public import QGCT.Quantum.ContourForced
public import QGCT.Quantum.CanopyRetire
public import QGCT.Quantum.RidgeLift
public import QGCT.Quantum.TowerRelease

/-!
# Bounded assignments with simultaneous projection savings
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


/-- The local consequence of the late projections. The counterfactual
word y agrees with x on E and at all live sites before q. The entire
E-cube above y is available, including coordinates assigned at x. -/
def TestsAt (D : Frame C A π) (E : Finset (Fin n)) (q : Fin C.size)
    (x : BitString n) :=
  π x ∧ ∀ i ∈ E, ∃ y, π y ∧ Fixed y x E ∧ Varies x y D.active ∧
    (∀ v ∈ D.live, v < q → sig C v x = sig C v y) ∧
    ∀ u, Varies y u E → π u ∧ sig C D.out u = u i

/-- A fixed or positive-copy replacement valid on the indicated domain. -/
def SavesAt (D : Frame C A π) (P : BitString n → Prop) (g : Fin C.size) :=
  ∃ f, Light f ∧ f.deps ⊆ (D.form g).deps ∧
    ∀ x, P x → sig C g x = f.eval (traceAt C x)

def LabTest (D : Frame C A π) (i : Fin n) (E S R : Finset (Fin n))
    (z x : BitString n) :=
  D.TestsAt E (D.marker i) x ∧ Fixed x D.z R ∧ Fixed x z S

/-- A bounded set of active coordinates together with an assignment
and sites saved on the resulting local tests. The marker anchors the
later separation into early payments and a reserve. -/
structure Trial (D : Frame C A π) (k K e : ℕ) where
  pivot : Fin n
  labels : Finset (Fin n)
  retire : Finset (Fin n)
  value : BitString n
  old : Finset (Fin n)
  gains : Finset (Fin C.size)
  focus : pivot ∈ labels
  active : labels ⊆ D.active
  chosen : retire ⊆ labels
  cheap : D.expense (.input pivot) ≤ k
  anchor : D.marker pivot ∈ gains
  paid : gains ⊆ D.mass
  rate : 4*retire.card ≤ gains.card
  cost : labels.card + gains.card ≤ e
  free : old ⊆ A \ D.active
  fee : old.card ≤ e*(k*K)+e*K
  valid : ∀ g ∈ gains, D.SavesAt (D.LabTest pivot labels retire old value) g

namespace Trial

variable {a b : D.Trial k K e} {L M : Finset (D.Trial k K e)}

def Separate (a b : D.Trial k K e) :=
  Disjoint a.labels b.labels ∧ Disjoint a.gains b.gains

def Packed (L : Finset (D.Trial k K e)) := Set.Pairwise (L : Set (D.Trial k K e)) Separate

def keys (L : Finset (D.Trial k K e)) := L.image pivot

def savings (L : Finset (D.Trial k K e)) := L.biUnion gains

def footprint (L : Finset (D.Trial k K e)) := L.biUnion labels

def assigned (L : Finset (D.Trial k K e)) := L.biUnion retire

def stamp (a : D.Trial k K e) := (D.marker a.pivot).val

lemma keys_sub (L : Finset (D.Trial k K e)) : keys L ⊆ D.active := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact a.active a.focus

lemma footprint_sub (L : Finset (D.Trial k K e)) : footprint L ⊆ D.active :=
  biUnion_subset.mpr fun a _ => a.active

lemma marker_lt (a : D.Trial k K e) (hg : g ∈ D.readers (.input a.pivot)) :
    a.stamp ≤ g.val := by
  have h : (D.readers (.input a.pivot)).Nonempty := ⟨g,hg⟩
  unfold stamp marker
  rw [dite_eq_left h]
  exact min'_le _ _ hg

end Trial

end QGCT.Quantum.Residual.Frame
