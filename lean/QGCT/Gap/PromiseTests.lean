module

public import QGCT.Gap.ExactOrTransfer

/-!
# Partial truth tables with independent seven-bit extensions

Keep the old zero rows across all sections. On the old one rows
prescribe a one only when the new section is rejected. The two
old labels can themselves be specified on arbitrary subsets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

structure Tests (r : ℕ) where
  zeros : Set (BitString r)
  ones : Set (BitString r)

variable {T : Tests r} {U : Tests n} {p : Program signature n k}

structure Both (T : Tests r) : Prop where
  zero : T.zeros.Nonempty
  one : T.ones.Nonempty

structure Passes (T : Tests r) (g : Wire r) : Prop where
  zero : ∀ s ∈ T.zeros, g s = false
  one : ∀ s ∈ T.ones, g s = true

def full (g : Wire r) : Tests r := ⟨{s | g s = false},{s | g s = true}⟩

def layer (e : Vertex ⊕ Fin r ≃ Fin n) (T : Tests r) : Tests n :=
  ⟨{x | seven (left e x) = false ∧ right e x ∈ T.zeros},
    {x | (seven (left e x) = true ∧ right e x ∈ T.zeros) ∨
      (seven (left e x) = false ∧ right e x ∈ T.ones)}⟩

def expand (T : Tests r) : (m : ℕ) → Tests (r+7*m)
  | 0 => T
  | m+1 => layer (next (r+7*m)) (expand T m)

theorem both_full (hg : ¬ Static g) : Both (full g) :=
  ⟨nonstatic_values hg false,nonstatic_values hg true⟩

theorem passes_full (g : Wire r) : Passes (full g) g := ⟨fun _ h => h,fun _ h => h⟩

theorem full_eq {h : Wire r} (hp : Passes (full g) h) : h = g := by
  funext s
  cases hs : g s
  · exact hp.zero s hs
  exact hp.one s hs

theorem Passes.nonstatic (hp : Passes T g) (h : Both T) : ¬ Static g := by
  obtain ⟨s,hs⟩ := h.zero
  obtain ⟨t,ht⟩ := h.one
  rintro ⟨c,rfl⟩
  exact Bool.false_ne_true ((hp.zero s hs).symm.trans (hp.one t ht))

theorem Both.step (h : Both T) (e : Vertex ⊕ Fin r ≃ Fin n) : Both (layer e T) := by
  obtain ⟨s,hs⟩ := h.zero
  obtain ⟨t,ht⟩ := h.one
  exact ⟨⟨install e (ground 7) s,by simp [layer,show seven (ground 7) = false from seven_zero,hs]⟩,
    ⟨install e (ground 7) t,by simp [layer,show seven (ground 7) = false from seven_zero,ht]⟩⟩

theorem Both.expand (h : Both T) (m : ℕ) : Both (Promise.expand T m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Promise.expand]; exact ih.step _

theorem Passes.step (hp : Passes T g) (e : Vertex ⊕ Fin r ≃ Fin n) :
    Passes (layer e T) (joined e g) := by
  constructor
  · rintro x ⟨ha,hb⟩
    simp [joined,ha,hp.zero _ hb]
  rintro x (⟨ha,hb⟩|⟨ha,hb⟩)
  · simp [joined,ha]
  simp [joined,hp.one _ hb]

theorem Passes.chain (hp : Passes T g) (m : ℕ) :
    Passes (expand T m) (Isolation.chain g m) := by
  induction m with
  | zero => exact hp
  | succ m ih => rw [expand,Isolation.chain]; exact ih.step _

theorem Passes.section (hp : Passes (layer e T) f) {s : BitString r} (hs : s ∈ T.zeros)
    (p : Row) : f (install e p s) = seven p := by
  cases hh : seven p
  · exact hp.zero _ (by simp [layer,hh,hs])
  exact hp.one _ (by simp [layer,hh,hs])

theorem Passes.rise (hp : Passes (layer e T) f) {s : BitString r} (hs : s ∈ T.ones)
    (p : Row) (hr : seven p = false) : f (install e p s) = true :=
  hp.one _ (by simp [layer,hr,hs])

theorem recover (h : Both T) (hp : Passes (layer e T) f)
    (ht : f ∈ available interpretation p) :
    ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∈ available interpretation Q ∧ Passes T u ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ p.cost bcost ∧ Q.cost notCost ≤ p.cost notCost := by
  obtain ⟨s,hs⟩ := h.zero
  obtain ⟨t,ht'⟩ := h.one
  obtain ⟨q,hq,j,Q,u,hQ,hc,hk⟩ := ExactOr.extract ⟨s,hp.section hs⟩
    (fun p hr => ⟨t,hp.rise ht' p hr⟩) ht
  refine ⟨j,Q,u,hQ,⟨?_,?_⟩,hk⟩
  · exact fun s hs => hc.dark s (ExactOr.outside_low.mpr (hp.section hs))
  exact fun t ht => hc.lit t (hp.rise ht q hq)

theorem inverse (h : Both T) {F : Wire (r+7*m)} {t : Program signature (r+7*m) k}
    (hp : Passes (expand T m) F) (ht : F ∈ available interpretation t) :
    ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∈ available interpretation Q ∧ Passes T u ∧
      j + 11*m ≤ k ∧ Q.cost bcost + 11*m ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  induction m generalizing k with
  | zero => exact ⟨k,t,F,ht,hp,le_rfl,le_rfl,le_rfl⟩
  | succ m ih =>
    rw [expand] at hp
    obtain ⟨j,Q,u,hQ,hu,hb,hb',hn⟩ := recover (h.expand m) hp ht
    obtain ⟨l,R,v,hR,hv,hc,hc',hn'⟩ := ih hu hQ
    exact ⟨l,R,v,hR,hv,by omega,by omega,hn'.trans hn⟩

end QGCT.Gap.PairTests.Isolation.Promise
