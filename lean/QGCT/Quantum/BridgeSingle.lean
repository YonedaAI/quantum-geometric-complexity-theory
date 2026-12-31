module

public import QGCT.Quantum.BridgeBalance

/-!
# Every positive density of single readers raises the coefficient

A single reader means that all occurrences of this raw variable
are in one gate, irrespective of the number of slots used there.
This condition is imposed only on the variables being counted.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Components QGCT.Quantum.Shield

namespace QGCT.Quantum.Bridge

variable {m q : ℕ} {G : Circuit signature (m*m) 1} {S : Finset (Fin (m*m))}

def singles (G : Circuit signature (m*m) 1) := (arcInputs m).filter fun i =>
  ∀ p r : G.Slot, G.slotWire p = .input i → G.slotWire r = .input i → p.1 = r.1

private lemma op_small (op : Op) (h : ¬Binary op) : signature.Arity op < 2 := by
  cases op <;> simp [Binary] at h <;> decide +revert

private lemma size_parameter (hq : 0 < q) (hm : minimumOrder q ≤ m) :
    100*q ≤ m := by
  have h := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) q
  have hh : rounds q ≤ m := by unfold minimumOrder at hm;dsimp at hm;omega
  unfold rounds at hh
  omega

private lemma dense_unary (hq : 0 < q) (hm : minimumOrder q ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hd : m*m ≤ q*(unary G).card) :
    (3*(128*q^3)+1)*(m*m) ≤ 128*q^3*G.size := by
  let k := rounds q
  have hk : 0 < k := by unfold k rounds; positivity
  change k + (12*cost k+30) + threshold k + 100*(6*q)*(capacity (cost k)+2) ≤ m at hm
  have h := nonbinary hk (by omega) (by omega) hc
  have hq' : 1 ≤ q^3 := Nat.one_le_pow _ _ hq
  have hm' : 1 ≤ m := by omega
  have he : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₀ : 100000*(m*m) ≤ k*(unary G).card := by
    have hh : 100000*q ≤ k := by
      have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) q
      unfold k rounds
      omega
    linarith only [hd,Nat.mul_le_mul_right (unary G).card hh]
  have h₁ : (3*(k+257)+99000)*(m*m) ≤ (k+257)*G.size := by
    linarith only [h,h₀,he,congrArg (fun a => k*a) he,Nat.mul_le_mul_right m
      (show k ≤ m by omega),Nat.zero_le (m*m),Nat.zero_le m]
  have h₂ : k+257 ≤ 128*q^3*99000 := by unfold k rounds;omega
  apply le_of_mul_le_mul_left _ (show 0 < k+257 by omega)
  linarith only [Nat.mul_le_mul_right (m*m) h₂,Nat.mul_le_mul_left (128*q^3) h₁]

theorem single_density (hq : 0 < q) (hm : minimumOrder (2*q) ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hd : m*m ≤ q*(singles G).card) :
    (3*(1024*q^3)+1)*(m*m) ≤ 1024*q^3*G.size := by
  classical
  have hm' := size_parameter (q:=2*q) (by omega) hm
  have hs : 1 < (singles G).card := by
    by_contra! h
    have hh := Nat.mul_le_mul_left q h
    nlinarith
  have hS : singles G ⊆ arcInputs m := filter_subset _ _
  have hr : Resilient (directedHamiltonian m) (singles G) 1 :=
    fun i hi => hamiltonian_resilient (by omega) i (hS hi)
  obtain ⟨R⟩ := readers_exist hc hr hs (fun _ hi => (mem_filter.mp hi).2)
  have hi := R.marker_injective hc hr hs
  let A := univ.filter (fun i : ↥(singles G) => Binary (G.program.lines (R.marker i)).op)
  have h₁ : Aᶜ.image R.marker ⊆ unary G := by
    apply image_subset_iff.mpr
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,op_small _ (fun ht =>
      mem_compl.mp h (mem_filter.mpr ⟨mem_univ _,ht⟩))⟩
  let B := A.image Subtype.val
  have hB : B ⊆ singles G := image_subset_iff.mpr fun i _ => i.property
  have hcard : (singles G).card ≤ B.card + (unary G).card := by
    have hh := card_le_card h₁
    rw [card_image_of_injective _ hi] at hh
    unfold B
    rw [card_image_of_injective _ Subtype.val_injective]
    have he := card_add_card_compl A
    rw [Fintype.card_coe] at he
    omega
  rw [show 1024*q^3 = 128*(2*q)^3 by ring]
  by_cases hu : m*m ≤ 2*q*(unary G).card
  · exact dense_unary (by omega) hm hc hu
  let F : Readers G B := ⟨fun i => R.slot ⟨i.val,hB i.property⟩,
    fun i => R.source _,fun i p h => R.sole ⟨i.val,hB i.property⟩ p h⟩
  have hf (i : ↥B) : Binary (G.program.lines (F.marker i)).op := by
    obtain ⟨j,hj,hji⟩ := mem_image.mp i.property
    have h : (⟨i.val,hB i.property⟩ : ↥(singles G)) = j := Subtype.ext hji.symm
    change Binary (G.program.lines (R.marker _)).op
    rw [h]
    exact (mem_filter.mp hj).2
  exact dense (by omega) hm hc F (hB.trans hS) hf (by linarith only [hd,hu,Nat.mul_le_mul_left q hcard])

theorem single_density_eventual (q : ℕ) (hq : 0 < q) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ G : Circuit signature (m*m) 1,
      G.Computes interpretation (single (directedHamiltonian m)) →
      m*m ≤ q*(singles G).card → (3*(1024*q^3)+1)*(m*m) ≤ 1024*q^3*G.size := by
  filter_upwards [Filter.eventually_ge_atTop (minimumOrder (2*q))] with m hm G hc hd
  exact single_density hq hm hc hd

end QGCT.Quantum.Bridge
