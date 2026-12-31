module

public import QGCT.Quantum.GuardUpdate

/-!
# Eliminating a collection of thin gates

When none of the chosen formulas refers to another chosen gate, all
can be replaced in a single parallel operation. An output remains live
even if it is a constant.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

variable {T : Finset (Fin C.size)}

structure Separate (T : Finset (Fin C.size)) : Prop where
  thin : T ⊆ D.thin
  apart : ∀ g ∈ T, ∀ h ∈ T, Wire.gate h ∉ (D.form g).deps

def relay (g : Fin C.size) : Atom (Wire n C.size) :=
  match D.form g with
  | .pass a => a
  | .pair .. => .fixed false

lemma relay_form {g : Fin C.size} (h : g ∈ D.thin) : D.form g = .pass (D.relay g) := by
  have hn := (mem_sdiff.mp h).2
  cases he : D.form g with
  | pass a => simp [relay,he]
  | pair => exact (hn (D.mem_binary.mpr (by rw [he];rfl))).elim

def skip (T : Finset (Fin C.size)) : Wire n C.size → Atom (Wire n C.size)
  | .input i => .lit (.input i) true
  | .gate g => if g ∈ T then D.relay g else .lit (.gate g) true

def passThrough (h : D.Separate T) : D.Update where
  remaining := D.active
  sub := le_rfl
  kept := D.live \ T.erase D.out
  output := mem_sdiff.mpr ⟨D.keep,notMem_erase _ _⟩
  hard := fun _ hg => mem_sdiff.mpr ⟨D.binary_subset hg,
    fun ht => (mem_sdiff.mp (h.thin (mem_erase.mp ht).2)).2 hg⟩
  value := D.z
  same := fun _ _ _ => rfl
  add := Wire.elim (fun _ => ∅) D.context
  op := D.skip T
  free := by
    intro w
    cases w with
    | input => exact disjoint_empty_left _
    | gate g => exact D.free g
  before := by
    intro g w hw q hq
    cases w with
    | input => simp [skip,Atom.deps] at hq
    | gate t =>
      have ht := D.prior _ _ hw
      by_cases hs : t ∈ T
      · have hq' : Wire.gate q ∈ (D.form t).deps := by
          rw [D.relay_form (h.thin hs)]
          rw [skip,ite_eq_left hs] at hq
          exact hq
        have hb := D.prior _ _ hq'
        exact ⟨mem_sdiff.mpr ⟨hb.1,fun h' => h.apart t hs q (mem_erase.mp h').2 hq'⟩,
          hb.2.trans ht.2⟩
      simp [skip,hs,Atom.deps] at hq
      subst q
      exact ⟨mem_sdiff.mpr ⟨ht.1,fun h' => hs (mem_erase.mp h').2⟩,ht.2⟩
  explain := by
    intro w x hx
    cases w with
    | input => rfl
    | gate g =>
      rw [skip]
      split
      · rename_i hg
        have he := D.explain g x hx
        rw [D.relay_form (h.thin hg)] at he
        exact he
      rfl

lemma bypass_bound (h : D.Separate T) (hd : D.Bound P) :
    (D.passThrough h).apply.Bound (3*P) := by
  rw [show 3*P=P+2*P by omega]
  apply Update.bound _ hd
  intro w
  cases w with
  | input => exact card_empty.le.trans (Nat.zero_le _)
  | gate g => exact hd g

lemma bypass_live (h : D.Separate T) (ho : D.out ∉ T) :
    (D.passThrough h).apply.live.card + T.card = D.live.card := by
  change (D.live \ T.erase D.out).card + T.card = D.live.card
  rw [erase_eq_of_notMem ho,card_sdiff_add_card_eq_card (h.thin.trans sdiff_subset)]

end QGCT.Quantum.Guard.Chart
