module

public import QGCT.Catalog.SATCoinSpace

/-!
# Canonical labels on all branches with one-bit outputs

A valid final verdict implies every earlier output contains at most
one bit. Canonical encoding therefore fits on each such branch, even
if other branches of the same machine produce malformed output.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Trail

variable {P : MultiTapePTM k Bool Q} {x y z ca cb cc : List Bool}
  {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {e : Bool} {i : Addr} {σ : Addr → Bool}

theorem output_mono (P : MultiTapePTM k Bool Q) (a : Cfg k Bool Q x) (ca : List Bool) :
    a.output.length ≤ (P.stepCoins ca a).output.length := by
  induction ca generalizing a with
  | nil => exact le_rfl
  | cons f ca ih =>
    refine le_trans ?_ (ih ((move P f).step a))
    cases h : a.state with
    | none => rw [step_of_halt h]
    | some q =>
      rw [step_of_state h]
      simp [Action.apply]

theorem scan_prefix {w : WorkOutputSnap k Bool Q} (hw : w ∈ scan P p a ca) :
    ∃ u v, ca = u ++ v ∧ w = (P.stepCoins u a).workOutputSnap := by
  induction ca generalizing a with
  | nil => simp [scan] at hw
  | cons f ca ih =>
    rw [scan,List.mem_append] at hw
    rcases hw with h|h
    · rw [jump] at h
      split at h
      · contradiction
      exact ⟨[f],ca,rfl,List.mem_singleton.mp h⟩
    obtain ⟨u,v,hc,hv⟩ := ih h
    exact ⟨f :: u,v,congrArg (f :: ·) hc,hv⟩

theorem scan_fits (hs : P.toNTM.RunsInSpace x S) (ht : ca.length ≤ T)
    (ho : (P.stepCoins ca (P.toNTM.initCfg x)).output.length ≤ 1) (p : ℕ) :
    ∀ w ∈ scan P p (P.toNTM.initCfg x) ca, SnapshotFits (min S (k*(T+1))) w := by
  intro w hw
  obtain ⟨u,v,rfl,rfl⟩ := scan_prefix hw
  rw [P.stepCoins_append] at ho
  rw [List.length_append] at ht
  exact prefix_fits hs (by omega) ((output_mono P _ v).trans ho)

def pack (S : ℕ) (l : List (WorkOutputSnap k Bool Q)) :
    List (CanonicalSnapshot k Q S) :=
  if h : ∀ w ∈ l, SnapshotFits S w then
    (l.attachWith (SnapshotFits S) h).map (encodeSnap S)
  else []

variable {u v : List (WorkOutputSnap k Bool Q)}

theorem pack_length (hu : ∀ w ∈ u, SnapshotFits S w) : (pack S u).length = u.length := by
  rw [pack,dite_eq_left hu,List.length_map,List.length_attachWith]

theorem pack_inj (hu : ∀ w ∈ u, SnapshotFits S w) (hv : ∀ w ∈ v, SnapshotFits S w)
    (he : pack S u = pack S v) : u = v := by
  rw [pack,pack,dite_eq_left hu,dite_eq_left hv] at he
  have hh := List.map_injective_iff.mpr (encodeSnap_injective S) he
  simpa only [List.attachWith_map_subtype_val] using
    congrArg (List.map Subtype.val) hh


end Coins

end QGCT.Catalog.Split
