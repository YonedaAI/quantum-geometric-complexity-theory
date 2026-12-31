module

public import QGCT.Quantum.EscapeWidth
public import QGCT.Quantum.PivotalSlots

/-!
# Bounded forward regions stopping at reserved readers

Only bounded neighborhoods are used in a projection. The iteration closes under all successors, with no restriction on how different paths share gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)


abbrev users (C : Circuit signature (m*m) 1) (g : Fin C.size) := readers C (.gate g)

@[simp] lemma mem_users : h ∈ users C g ↔ Feeds C g h := by simp [users,readers,Feeds]

/-- Each new layer consists of binary gates of bounded fan-out
whose exits have already been enclosed or are reserved readers. -/
def layer (A : Finset (Gain C (arcInputs m))) (k : ℕ) : ℕ → Finset (Fin C.size)
  | 0 => ∅
  | t+1 => (available A).filter fun g =>
    Binary C g ∧ C.outputs 0 ≠ .gate g ∧ (users C g).card ≤ k ∧
    users C g ⊆ reserved A ∪ layer A k t

lemma layer_step : g ∈ layer A k (t+1) ↔ g ∈ available A ∧
    Binary C g ∧ C.outputs 0 ≠ .gate g ∧ (users C g).card ≤ k ∧
    users C g ⊆ reserved A ∪ layer A k t := by rw [layer,mem_filter]

lemma layer_sub : layer A k t ⊆ available A := by
  cases t with
  | zero => simp [layer]
  | succ t => exact fun _ h => (layer_step.mp h).1

lemma layer_mono : layer A k t ⊆ layer A k (t+1) := by
  induction t with
  | zero => simp [layer]
  | succ t ih =>
    intro g hg
    obtain ⟨a,b,c,d,e⟩ := layer_step.mp hg
    exact layer_step.mpr ⟨a,b,c,d,e.trans (union_subset_union_right ih)⟩

lemma outside (hg : g ∈ available A) : g ∉ reserved A :=
  mem_compl.mp (mem_sdiff.mp (mem_sdiff.mp hg).1).1

/-- A finite region with arbitrary internal reuse. -/
def Enclosed (A : Finset (Gain C (arcInputs m))) (P : Finset (Fin C.size)) :=
  ∀ g ∈ P, g ∉ reserved A →
    Binary C g ∧ C.outputs 0 ≠ .gate g ∧ users C g ⊆ P

lemma envelope (hg : g ∈ reserved A ∪ layer A k t) :
    ∃ P : Finset (Fin C.size), g ∈ P ∧ Enclosed A P ∧ P.card ≤ (k+1)^t := by
  induction t generalizing g with
  | zero =>
    have hr : g ∈ reserved A := by simpa [layer] using hg
    exact ⟨{g},by simp,fun r h hn => (hn ((mem_singleton.mp h).symm ▸ hr)).elim,by simp⟩
  | succ t ih =>
    rcases mem_union.mp hg with hr|hl
    · exact ⟨{g},by simp,fun r h hn => (hn ((mem_singleton.mp h).symm ▸ hr)).elim,
        by simpa using Nat.one_le_pow (t+1) (k+1) (by omega)⟩
    obtain ⟨_,hb,ho,hk,hs⟩ := layer_step.mp hl
    choose! F ht he hc using fun r hr => ih (g := r) (hs hr)
    let Q := (users C g).biUnion F
    refine ⟨insert g Q,mem_insert_self _ _,?_,?_⟩
    · intro r hr nr
      rcases mem_insert.mp hr with rfl|hr
      · exact ⟨hb,ho,fun j hj => mem_insert_of_mem
          (mem_biUnion.mpr ⟨j,hj,ht j hj⟩)⟩
      obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hr
      obtain ⟨b,o,s⟩ := he j hj r hr nr
      exact ⟨b,o,fun l hl => mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,s hl⟩)⟩
    · have hQ : Q.card ≤ k*(k+1)^t :=
        (Scope.Masking.Anchors.union_cost hc).trans (Nat.mul_le_mul_right _ hk)
      have hp : 0 < (k+1)^t := pow_pos (by omega) _
      have := card_insert_le g Q
      rw [pow_succ',add_mul,one_mul]
      omega

end QGCT.Quantum.Escape
