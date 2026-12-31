module

public import QGCT.Gap.GuardExtract
public import QGCT.Gap.PromiseBalanced

/-!
# Shared circuits for simultaneous partial tests

The main output must separate the two row classes.
Each side output is prescribed only on the negative class.
Those side outputs must vary on this class for the inverse
construction to guarantee their availability.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}


def Active (T : Tests r) (U : Pool r) : Prop :=
  ∀ w ∈ U, Varies T.zeros w

structure Solves (T : Tests n) (U : Pool n) (t : Program signature n k) : Prop where
  main : ∃ f ∈ available interpretation t, Passes T f
  aux : ∀ w ∈ U, ∃ y ∈ available interpretation t, Set.EqOn y w T.zeros

def along (U : Pool r) : (m : ℕ) → Pool (r+7*m)
  | 0 => U
  | m+1 => extend (next (r+7*m)) (along U m)

theorem Varies.of_eq {S Z : Set (BitString r)} {u v : Wire r}
    (h : Varies S u) (hs : S ⊆ Z) (he : Set.EqOn v u S) : Varies Z v := by
  obtain ⟨s,ha,t,hb,hne⟩ := h
  exact ⟨s,hs ha,t,hs hb,fun ht => hne ((he ha).symm.trans (ht.trans (he hb)))⟩

theorem Varies.nonstatic {S : Set (BitString r)} {u : Wire r}
    (h : Varies S u) : ¬ Static u := by
  obtain ⟨s,_,t,_,hne⟩ := h
  rintro ⟨b,rfl⟩
  exact hne rfl

theorem Active.step (h : Active T U) (e : Vertex ⊕ Fin r ≃ Fin n) :
    Active (layer e T) (extend e U) := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨s,hs,t,ht,hne⟩ := h w hw
  exact ⟨install e (ground 7) s,by simp [layer,show seven (ground 7) = false from seven_zero,hs],
    install e (ground 7) t,by simp [layer,show seven (ground 7) = false from seven_zero,ht],by simpa⟩

theorem Active.many (h : Active T U) (m : ℕ) :
    Active (expand T m) (along U m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [along,expand]; exact ih.step _

theorem recover (h : Both T) (hu : Active T U) (hp : Solves (layer e T) (extend e U) t) :
    ∃ j, ∃ Q : Program signature r j, Solves T U Q ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  obtain ⟨s,hs⟩ := h.zero
  obtain ⟨a,ha⟩ := h.one
  obtain ⟨f,hf,he⟩ := hp.main
  obtain ⟨p,hr,j,Q,u,hQ,hc,hh,hk⟩ := extract_all ⟨s,he.section hs⟩
    (fun p hr => ⟨a,he.rise ha p hr⟩) hf
  have hZ : T.zeros ⊆ fiber e f := fun _ hv => ExactOr.outside_low.mpr (he.section hv)
  refine ⟨j,Q,⟨⟨u,hQ,⟨fun s hs => hc.dark s (hZ hs),fun a ha => hc.lit a (he.rise ha p hr)⟩⟩,
    ?_⟩,hk⟩
  intro w hw
  obtain ⟨z,hz,hz'⟩ := hp.aux _ ⟨w,hw,rfl⟩
  have hw' : Set.EqOn (z ∘ install e p) w T.zeros := by
    intro v hv
    simpa using hz' (show install e p v ∈ (layer e T).zeros by simp [layer,hr,hv])
  obtain ⟨y,hy,hy'⟩ := hh z hz ((hu _ hw).of_eq hZ hw')
  exact ⟨y,hy,fun _ hv => (hy' (hZ hv)).trans (hw' hv)⟩

theorem inverse (h : Both T) (hu : Active T U) {p : Program signature (r+7*m) k}
    (hp : Solves (expand T m) (along U m) p) :
    ∃ j, ∃ Q : Program signature r j, Solves T U Q ∧
      j + 11*m ≤ k ∧ Q.cost bcost + 11*m ≤ p.cost bcost ∧ Q.cost notCost ≤ p.cost notCost := by
  induction m generalizing k with
  | zero => exact ⟨k,p,hp,le_rfl,le_rfl,le_rfl⟩
  | succ m ih =>
    rw [expand,along] at hp
    obtain ⟨j,Q,hQ,hb,hb',hn⟩ := recover (h.expand m) (hu.many m) hp
    obtain ⟨l,R,hR,hc,hc',hn'⟩ := ih hQ
    exact ⟨l,R,hR,by omega,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Guard
