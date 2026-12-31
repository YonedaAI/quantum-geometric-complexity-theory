module

public import QGCT.Consistency.Critical

/-!
# Counting critical endpoints in a selected interval

A selected variable contributes once as an input wire and once
through its critical endpoint. The endpoints used for this second
charge are distinct whenever each pair of selected coordinates
admits a parity restriction. Each gate can supply at most one
unit of net charge after accounting for its own wire.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


variable {g : BooleanFunction n} {i l : Fin n} {s : Finset (Fin n)}

theorem charge (c : Circuit signature n 1) (hc : c.NoDeadGates)
    (he : ∀ w, g w = c.eval interpretation w 0)
    (hs : 2 ≤ s.card) (hp : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → Exposes g i l) :
    2*s.card + c.size ≤ (∑ v, c.outDeg v) + 2 := by
  let E := s.image c.criticalEndpoint
  let A := s.image (Wire.input (gateCount := c.size))
  let B := univ.image (Wire.gate (inputCount := n) (gateCount := c.size))
  have hE : E.card = s.card := by
    apply card_image_of_injOn
    intro i hi l hl hil
    by_contra hn
    exact disjoint_left.mp (disjoint c hc he hn (hp i hi l hl hn))
      (c.criticalEndpoint_mem i) (hil.symm ▸ c.criticalEndpoint_mem l)
  have hA : A.card = s.card := card_image_of_injective _ (fun _ _ => Wire.input.inj)
  have hB : B.card = c.size :=
    (card_image_of_injective _ (fun _ _ => Wire.gate.inj)).trans (card_fin _)
  have hzero (v : Wire n c.size) (hv : v ∈ A ∨ v ∈ B ∨ v ∈ E) (h : c.outDeg v = 0) :
      v ∈ c.outputsFinset := by
    cases v with
    | gate k => exact hc k h
    | input i =>
      have hi : i ∈ s := by
        rcases hv with h | h | h
        · simpa [A] using h
        · simp [B] at h
        · obtain ⟨l,hl,hl'⟩ := mem_image.mp h
          have hh := c.criticalEndpoint_mem l
          rw [hl',List.mem_toFinset,c.input_mem_criticalPath_iff] at hh
          exact hh.symm ▸ hl
      obtain ⟨l,hl,hne⟩ := exists_mem_ne (show 1 < s.card by omega) i
      exact essential c he hne.symm (hp i hi l hl hne.symm) h
  have hh (v : Wire n c.size) :
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) + (if v ∈ E then 1 else 0) ≤
        c.outDeg v + (if v ∈ c.outputsFinset then 2 else 0) := by
    have hab : v ∈ A → v ∉ B := by
      intro ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      simp [B] at hb
    have hne : v ∈ E → c.outDeg v ≠ 1 := by
      intro he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact c.outDeg_criticalEndpoint_ne_one i
    specialize hzero v
    clear * - hab hne hzero
    grind
  have h := sum_le_sum (s := univ) (fun v _ => hh v)
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,mul_one,
    hA,hB,hE] at h
  have := c.card_outputsFinset_le
  omega

theorem lower (hp : ∀ i ∈ s, ∀ l ∈ s, i < l → Exposes g i l) :
    2*s.card - 2 ≤ complexity interpretation (single g) := by
  by_cases hs : 2 ≤ s.card
  · obtain ⟨c₀,hg,hz⟩ := exists_computes_size_eq_complexity (I := interpretation)
      (f := single g)
    obtain ⟨c,hc,hl,he,_⟩ := c₀.exists_noDeadGates
    have hh (w) : g w = c.eval interpretation w 0 :=
      ((congrFun (he interpretation w) 0).trans (Circuit.computes_single_iff.mp hg w)).symm
    have hn : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → Exposes g i l := by
      intro i hi l hl hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact hp i hi l hl h
      · exact (hp l hl i hi h).swap h.ne
    have := charge c hc hh hs hn
    have := c.sum_outDeg_le_of_fanInAtMost c.fanInAtMost_two
    omega
  omega

end Window

end Locks

end QGCT.Consistency
