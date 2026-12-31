module

public import QGCT.Quantum.OutletWidth

/-!
# Regions of bounded size terminating at direct readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

def localGate (D : Frame C A π) (k : ℕ) (g : Fin C.size) :=
  g ∈ D.binary ∧ g ≠ D.out ∧ D.weight g ≤ k

def chamber (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) : ℕ → Finset (Fin C.size)
  | 0 => ∅
  | t+1 => (D.rest k X Y).filter fun g =>
    D.localGate k g ∧ D.exits g ⊆ D.frontline k X Y ∪ D.chamber k X Y t

lemma chamber_step : g ∈ D.chamber k X Y (τ+1) ↔ g ∈ D.rest k X Y ∧
    D.localGate k g ∧ D.exits g ⊆ D.frontline k X Y ∪ D.chamber k X Y τ := by
  rw [chamber,mem_filter]

lemma chamber_sub (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (τ : ℕ) :
    D.chamber k X Y τ ⊆ D.rest k X Y := by
  cases τ with
  | zero => simp [chamber]
  | succ t => exact fun _ h => (chamber_step.mp h).1

lemma chamber_mono : D.chamber k X Y τ ⊆ D.chamber k X Y (τ+1) := by
  induction τ with
  | zero => simp [chamber]
  | succ t ih =>
    intro g hg
    obtain ⟨a,b,c⟩ := chamber_step.mp hg
    exact chamber_step.mpr ⟨a,b,c.trans (union_subset_union_right ih)⟩

def rim (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (t : ℕ) := D.chamber k X Y (t+1) \ D.chamber k X Y t

theorem pick_rim (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (hd : 0 < d) :
    ∃ t < d, d*(D.rim k X Y t).card ≤ C.size := by
  by_contra! h
  have grow (s : ℕ) (hs : s ≤ d) : s*(C.size+1) ≤ d*(D.chamber k X Y s).card := by
    induction s with
    | zero => simp
    | succ s ih =>
      have he : (D.rim k X Y s).card + (D.chamber k X Y s).card =
          (D.chamber k X Y (s+1)).card := card_sdiff_add_card_eq_card chamber_mono
      rw [Nat.succ_mul,← he,mul_add d,add_comm (d*_)]
      exact Nat.add_le_add (ih (by omega)) (h s hs)
  have hc : (D.chamber k X Y d).card ≤ C.size :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact Nat.not_succ_le_self _ ((Nat.le_of_mul_le_mul_left (grow d le_rfl) hd).trans hc)

def Contains (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U : Finset (Fin C.size)) : Prop :=
  ∀ g ∈ U, g ∉ D.frontline k X Y → D.localGate k g ∧ D.exits g ⊆ U

lemma localGate.fanout (h : D.localGate k g) : (D.exits g).card ≤ k :=
  le_trans (Nat.le_add_left _ _) h.2.2

lemma localGate.expense (h : D.localGate k g) : D.expense (.gate g) ≤ k :=
  le_trans (Nat.le_add_right _ _) h.2.2

lemma envelope (hg : g ∈ D.frontline k X Y ∪ D.chamber k X Y τ) :
    ∃ U, g ∈ U ∧ D.Contains k X Y U ∧ U.card ≤ (k+1)^τ := by
  induction τ generalizing g with
  | zero =>
    have hr : g ∈ D.frontline k X Y := by simpa [chamber] using hg
    exact ⟨{g},by simp,fun _ h hn => (hn ((mem_singleton.mp h).symm ▸ hr)).elim,by simp⟩
  | succ t ih =>
    rcases mem_union.mp hg with hr|hl
    · exact ⟨{g},by simp,fun _ h hn => (hn ((mem_singleton.mp h).symm ▸ hr)).elim,
        by simpa using Nat.one_le_pow (t+1) (k+1) (by omega)⟩
    obtain ⟨_,hb,hs⟩ := chamber_step.mp hl
    choose! F ht he hc using fun r hr => ih (g := r) (hs hr)
    let Q := (D.exits g).biUnion F
    refine ⟨insert g Q,mem_insert_self _ _,?_,?_⟩
    · intro r hr nr
      rcases mem_insert.mp hr with rfl|hr
      · exact ⟨hb,fun j hj => mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,ht j hj⟩)⟩
      obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hr
      obtain ⟨o,s⟩ := he j hj r hr nr
      exact ⟨o,fun l hl => mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,s hl⟩)⟩
    have hQ : Q.card ≤ k*(k+1)^t :=
      (Scope.Masking.Anchors.union_cost hc).trans (Nat.mul_le_mul_right _ hb.fanout)
    have hp : 0 < (k+1)^t := pow_pos (by omega) _
    have := card_insert_le g Q
    rw [pow_succ',add_mul,one_mul]
    omega

end Frame
end QGCT.Quantum.Residual
