module

public import QGCT.Gap.GuardXorNodes

/-!
# Ordering circuits with one inversion

Before the inverter all wires are monotone. Afterwards
the same argument works on ordered inputs for which the
inverter's output is also ordered.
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

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}

namespace Apex

variable {u v z : Wire (r+1)} {s : BitString r}


variable {a b : BitString n} {h : Wire n}

theorem increasing (hab : a ≤ b) (hi : ∀ u ∈ flipped t, u a ≤ u b)
    (hh : h ∈ available interpretation t) : h a ≤ h b := by
  induction t generalizing h with
  | empty =>
    obtain ⟨i,rfl⟩ := hh
    cases i with
    | input j => exact hab j
    | gate j => exact Fin.elim0 j
  | gate q l ih =>
    have hj := fun u hu => hi u (mem_flipped q l hu)
    rcases Set.mem_insert_iff.mp (available_step q l hh) with rfl|hh
    · obtain ⟨o,v⟩ := l
      have hm (i) := ih hj (show q.wireFunction interpretation (v i) ∈
        available interpretation q from ⟨_,rfl⟩)
      cases o with
      | const _ => exact le_rfl
      | and => exact inf_le_inf (hm 0) (hm 1)
      | or => exact sup_le_sup (hm 0) (hm 1)
      | not =>
        apply hi
        rw [flipped,dite_eq_left rfl]
        exact Set.mem_insert _ _
    exact ih hj hh

theorem monotone_of_none (hn : flipped t = ∅) (hh : h ∈ available interpretation t) :
    Monotone h := fun _ _ he => increasing he (by simp [hn]) hh

theorem no_flip (h : t.cost notCost = 0) : flipped t = ∅ := by
  induction t with
  | empty => rfl
  | gate q l ih =>
    obtain ⟨o,v⟩ := l
    change q.cost notCost + notCost o = 0 at h
    rw [flipped]
    split
    · next he =>
      subst o
      change q.cost notCost + 1 = 0 at h
      omega
    exact ih (by omega)

structure Lone (p : Program signature (r+1) k) (z : Wire (r+1)) : Prop where
  mem : z ∈ flipped p
  one : p.cost notCost ≤ 1

theorem Lone.prefix (H : Lone p z) :
    (∀ u ∈ flipped p, u = z) ∧ ∃ j, ∃ q : Program signature (r+1) j,
      flipped q = ∅ ∧ nodes q ⊆ nodes p ∧ Bool.not ∘ z ∈ available interpretation q := by
  induction p with
  | empty => exact (Set.notMem_empty _ H.mem).elim
  | gate p l ih =>
    obtain ⟨o,v⟩ := l
    obtain ⟨hz,hc⟩ := H
    change p.cost notCost + notCost o ≤ 1 at hc
    rw [flipped] at hz ⊢
    split at hz
    · next he =>
      subst o
      change p.cost notCost + 1 ≤ 1 at hc
      have hq := no_flip (t:=p) (by omega)
      rw [dite_eq_left rfl]
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · refine ⟨?_,_,p,hq,nodes_step _ _,⟨v 0,?_⟩⟩
        · intro u hu
          exact (Set.mem_insert_iff.mp hu).resolve_right (by simp [hq])
        funext s
        exact (Bool.not_not _).symm
      simp [hq] at hz
    · next he =>
      rw [dite_eq_right he]
      obtain ⟨h,j,q,hq,ht,hz⟩ := ih ⟨hz,by omega⟩
      exact ⟨h,j,q,hq,ht.trans (nodes_step _ _),hz⟩

theorem Lone.mono (H : Lone p z) : Monotone (Bool.not ∘ z) := by
  obtain ⟨_,_,q,hq,_,hz⟩ := H.prefix
  exact monotone_of_none hq hz

theorem Lone.compare (H : Lone p z) {a b : BitString (r+1)} (hab : a ≤ b)
    (hz : z a ≤ z b) (hw : w ∈ available interpretation p) : w a ≤ w b := by
  apply increasing hab _ hw
  intro u hu
  rwa [H.prefix.1 _ hu]

def corner (r : ℕ) (c : Bool) : BitString r := fun _ => c

def opposite (c : Bool) (w : Wire (r+1)) := w (Xor.pin c (corner r c)) ≠ c

def Bad (c : Bool) (w : Wire (r+1)) := Flat (Xor.pin c) w ∨ opposite c w

theorem pin_mono {s t : BitString r} {c d : Bool} (hc : c ≤ d) (hs : s ≤ t) : Xor.pin c s ≤ Xor.pin d t := by
  intro i
  cases i using Fin.cases
  · simpa [Xor.pin] using hc
  simpa [Xor.pin] using hs _

theorem below_corner (s : BitString r) : s ≤ corner r true := fun _ => Bool.le_true _
theorem above_corner (s : BitString r) : corner r false ≤ s := fun _ => Bool.false_le _

theorem flat_of_mono (hm : Monotone w) (hh : Bad c w) : Flat (Xor.pin c) w := by
  rcases hh with hh|hh
  · exact hh
  suffices h : ∀ s, w (Xor.pin c s) = !c from fun s => (h s).trans (h _).symm
  intro s
  unfold opposite at hh
  cases c with
  | false =>
    have he := hm (pin_mono (c:=false) le_rfl (above_corner s))
    rw [Bool.eq_true_of_not_eq_false hh] at he
    exact le_antisymm (Bool.le_true _) he
  | true =>
    have he := hm (pin_mono (c:=true) le_rfl (below_corner s))
    rw [Bool.eq_false_of_not_eq_true hh] at he
    exact le_antisymm he (Bool.false_le _)

theorem Lone.edges (H : Lone p z) (hn : ¬Flat (Xor.pin c) z) : opposite c z := by
  intro he
  have h := flat_of_mono (c:=c) H.mono (Or.inr (by
    unfold opposite
    simp [he]))
  apply hn
  intro s
  simpa using h s

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
