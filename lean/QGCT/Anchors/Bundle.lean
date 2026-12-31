module

public import QGCT.Anchors.Raw
public import QGCT.Anchors.Persistence

/-!
# A common family of adjacent SAT words for measurements and clause deletion
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

/-- The two maps specify distinct records on the positive and negative
sides. The same color occurs on both sides of every edge. -/
structure Bundle (f : Word → Bool) (d s : ℕ) where
  color : Bool
  pos : Fin s → BitString d
  neg : Fin s → BitString d
  pos_inj : Function.Injective pos
  neg_inj : Function.Injective neg
  yes : ∀ i, source (pos i) ∈ sat.language
  no : ∀ i, source (neg i) ∉ sat.language
  on : ∀ i, f (source (pos i)) = color
  off : ∀ i, f (source (neg i)) = color
  edge : ∀ i, Edge (source (pos i)) (source (neg i))

theorem tail_inj (u : BitString r → BitString (k+1)) :
    Function.Injective (fun v => Fin.append (u v) v) := by
  intro v w he
  funext i
  simpa only [Fin.append_right] using congrFun he (Fin.natAdd (k+1) i)

theorem bundle_at (h : Threshold f (span (k+1+(r+1))) k) :
    Nonempty (Bundle f (k+1+(r+1)) (2^r)) := by
  choose u j hp using collision h
  let w (v : BitString (r+1)) := Cycles.CloudGeometry.flip (j v) (u v)
  obtain ⟨b,a,ha⟩ := monochromatic (fun v => f (root k v (u v)))
  exact ⟨⟨b,fun i => Fin.append (u (a i)) (a i),fun i => Fin.append (w (a i)) (a i),
    (tail_inj u).comp a.injective,(tail_inj w).comp a.injective,
    fun i => (hp (a i)).1,fun i => (hp (a i)).2.1,ha,
    fun i => (hp (a i)).2.2.trans (ha i),fun _ => twins ..⟩⟩

theorem bundle (h : Threshold f (span d) k) (hk : k+2 ≤ d) :
    Nonempty (Bundle f d (2^(d-k-2))) := by
  have he : k+1+(d-k-2+1) = d := by omega
  have hu := bundle_at (f:=f) (r:=d-k-2) (k:=k) (by rwa [he])
  rwa [he] at hu

namespace Bundle
variable {s : ℕ} (B : Bundle f d s)

def cloud (hs : 0 < s) : Relay.Cloud f (span d) s where
  base := source (B.neg ⟨0,hs⟩)
  sample i := source (B.pos i)
  base_length := source_size _
  sample_length _ := source_size _
  dark := B.no _
  light := B.yes
  same i := (B.on i).trans (B.off _).symm
  orthogonal _ _ _ hu hv := B.pos_inj (orthogonal hu hv)

theorem opposed (i j : Fin s) : B.pos i ≠ B.neg j :=
  fun he => B.no j (he ▸ B.yes i)

end Bundle
end QGCT.Anchors
