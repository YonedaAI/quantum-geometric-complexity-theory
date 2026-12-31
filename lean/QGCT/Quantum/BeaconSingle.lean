module

public import QGCT.Quantum.BeaconTransmit
public import QGCT.Quantum.PromisedHamiltonian

/-!
# A full surcharge for inputs read at a single gate

Nonbinary readers use the existing charge for short gates. A binary
reader contributes the same amount via its own two vertex flags, with
only a lower-order loss to the late addresses.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Beacon

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Promised
open QGCT.Quantum.Localize QGCT.Quantum.Frontier

variable {m k : ℕ} {C : Circuit signature (m*m) 1}
    {A : Finset (Gain C (arcInputs m))} {S : Finset (Fin (m*m))}


theorem count (h : Pack A) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hs : S ⊆ Bridge.singles C) (ha : ∀ i ∈ S, ∀ g, Reads C i g → g ∉ covered A) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+S.card) ≤
      (k+55512)*C.size+196*(m*(m-1))+k*late k m := by
  let V := (leftovers A).biUnion (args C)
  have hv : V.card ≤ (leftovers A).card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _g ∈ leftovers A, 1 := by
        apply sum_le_sum
        intro g hg
        have hlt := (mem_filter.mp (mem_sdiff.mp hg).1).2
        exact card_image_le.trans (by rw [card_univ,Fintype.card_fin];omega)
      _ = _ := by simp
  let T := S.filter (fun i => Wire.input i ∈ V)
  have ht : T.card ≤ (leftovers A).card := by
    apply le_trans _ hv
    exact card_le_card_of_injOn Wire.input (fun _ ht => (mem_filter.mp ht).2)
      (fun _ _ _ _ he => Wire.input.inj he)
  have he := card_sdiff_add_card_eq_card (show T ⊆ S from filter_subset _ _)
  have hh := simultaneous h hk hm hm' hc (show S \ T ⊆ Bridge.singles C from
    sdiff_subset.trans hs) (by
      intro i hi g hg
      have hn := ha _ (mem_sdiff.mp hi).1 g hg
      refine ⟨hn,?_⟩
      by_contra hb
      have hl : g ∈ leftovers A :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hb⟩,hn⟩
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp hi).1,mem_biUnion.mpr ⟨g,hl,hg⟩⟩))
  linarith only [hh,Nat.mul_le_mul_left k ht,congrArg (k*·) he]

theorem finite (hk : 0 < k) (hm : Promised.cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*m)+k*(Bridge.singles C).card ≤ (k+55512)*C.size+200*(m*m) := by
  let A : Finset (Gain C (arcInputs m)) := ∅
  have h : Pack A := by constructor <;> simp [A]
  have he : covered A = ∅ := by ext; simp [covered,spent,A]
  unfold Promised.cutoff at hm
  have h₀ := (Nat.le_add_left _ _).trans hm
  have h₁ := (Nat.le_add_right _ _).trans hm
  have h₂ := (Nat.le_add_right _ _).trans h₁
  have h₃ := (Nat.le_add_right _ _).trans h₂
  have h₄ := (Nat.le_add_right _ _).trans h₃
  have hh := count h hk ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) hc
    (Subset.refl _) (fun _ _ _ _ => by simp [he])
  have ht : k*late k m ≤ m*m := by
    refine le_trans ?_ (Nat.mul_le_mul_right m h₀)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold late
    nlinarith [show 1 ≤ m by omega]
  have hn : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  linarith only [hh,ht,hn,congrArg (k*·) hn,Nat.mul_le_mul_right m h₄,Nat.zero_le m,
    Nat.zero_le (k*A.card),Nat.zero_le (k*(extra A).card)]

end QGCT.Quantum.Beacon
