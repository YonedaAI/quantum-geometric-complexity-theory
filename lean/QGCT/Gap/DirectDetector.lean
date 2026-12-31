module

public import QGCT.Gap.DirectAccounts

/-!
# Restriction by a disjunction of detectors

Monitor only gates that become inactive despite having
two active arguments. Their disjunction detects every
accepted row and rejects every row of the negative promise.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {r : ℕ} {S T : Pool r} {u v w : Wire r} {W : Finset (Wire r)} {G : Finset (Wire n)}

variable {ρ : Slice n r}

def alarm (W : Finset (Wire r)) : Wire r := fun a => decide (¬ DetectorsQuiet W a)

theorem alarm_ground (W : Finset (Wire r)) : alarm W (ground r) = false := by
  simp [alarm,quiet_zero]

theorem alarm_one (v : Wire r) : alarm {v} = normalize v := by
  funext a
  simp only [alarm,DetectorsQuiet,mem_singleton,forall_eq,normalize]
  cases v a <;> cases v (ground r) <;> decide

theorem alarm_more (W : Finset (Wire r)) (v : Wire r) :
    alarm (insert v W) = fun s => normalize v s || alarm W s := by
  funext s
  have hh : DetectorsQuiet (insert v W) s ↔ v s = v (ground r) ∧ DetectorsQuiet W s := by
    simp [DetectorsQuiet]
  apply Bool.eq_iff_iff.mpr
  simp only [alarm,decide_eq_true_eq,hh,normalize,Bool.or_eq_true,not_and_or]
  cases v s <;> cases v (ground r) <;> simp

theorem combine (hs : Signed S k) (hw : W.Nonempty) (h : ∀ w ∈ W, w ∈ S) :
    Signed (insert (alarm W) S) (k + (W.card-1)) := by
  induction W using Finset.induction_on with
  | empty => exact (not_nonempty_empty hw).elim
  | @insert v W hv ih =>
    have hh : v ∈ S := h _ (mem_insert_self _ _)
    have ha : Signed (insert (normalize v) S) k :=
      Record.reuse hs hh (by intro a b; simp [normalize])
    rcases W.eq_empty_or_nonempty with rfl|hw
    · simpa [alarm_one] using ha
    have hr := ih hw (fun w hu => h _ (mem_insert_of_mem hu))
    have hr' : Signed (insert (normalize v) (insert (alarm W) S)) (k + (W.card-1)) :=
      Record.reuse hr (Set.mem_insert_of_mem _ hh) (by intro a b; simp [normalize])
    have hg := Record.controlled (F:=Bool.or) (α:=true) (c:=true) hr'
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp)
    have hpos := card_pos.mpr hw
    rw [alarm_more,card_insert_of_notMem hv,
      show k + (W.card + 1 - 1) = k + (W.card - 1) + 1 by omega]
    exact hg.shrink (Set.insert_subset_insert (fun _ hu => Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hu)))

structure Fits (u : Wire r) (D : BitString r → Prop) (v : Wire r) : Prop where
  reject : ∀ s, D s → v s = false
  accept : ∀ s, u s = true → v s = true

theorem Fits.exact {u v : Wire r} (h : Fits u (fun a => u a = false) v) : v = u := by
  funext a
  cases he : u a with
  | false => exact h.reject a he
  | true => exact h.accept a he

theorem detector (ρ : Slice n r) (ht : P.Trimmed f)
    (hd : ∀ s, ρ.dark s → f (ρ.map s) = false) (ha : ∃ s, f (ρ.map s) = true) :
    ∃ v, Fits (f ∘ ρ.map) ρ.dark v ∧
      ∃ Q : Scheme (n:=r) (fun _ => False), Q.Trimmed v ∧
        Q.gates.card + 1 ≤ ρ.hidden.card + ∑ z ∈ P.gates, toll ρ P z := by
  obtain ⟨S,W,k,hs,hr,hb⟩ := track ρ P
  have hc : ρ.Cold f := fun s h => (hd _ h).trans (hd _ ρ.zero).symm
  have hh : Fits (f ∘ ρ.map) ρ.dark (alarm W) := by
    refine ⟨fun s hs' => by simp [alarm,hs.safe s hs'],?_⟩
    intro s h
    apply decide_eq_true
    intro he
    have hf := (hs.calm _ ht.output hc s he).trans (hd _ ρ.zero)
    exact Bool.eq_false_iff.mp hf h
  obtain ⟨s,hs'⟩ := ha
  have hu := hh.accept s hs'
  have hn : W.Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro h
    simp [alarm,h,DetectorsQuiet] at hu
  obtain ⟨R,hR,hc'⟩ := combine hr hn hs.available
  have hm := hR _ (Set.mem_insert _ _)
  rw [Seen,normalized_eq (alarm_ground W)] at hm
  have hg := hm.resolve_left (fun h => by simp [h] at hu)
  obtain ⟨Q,hQ,hQ'⟩ := R.trim hg
  have hw := card_pos.mpr hn
  exact ⟨_,hh,Q,hQ,by omega⟩

end QGCT.Gap.PairTests
