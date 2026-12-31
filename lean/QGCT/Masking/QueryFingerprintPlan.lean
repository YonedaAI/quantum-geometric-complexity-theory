module

public import QGCT.Masking.QueryReconstruction
public import QGCT.Masking.QueryParity
public import QGCT.Masking.QueryBranches

/-!
# A coherent branch for each Walsh character of the table

A list of k marked addresses fits in any budget of at least k bit
calls. The branch finishes on a fixed unit vector with the Walsh
character as its phase, including when some calls are idle.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Langlands.Arithmetic

namespace Coherent.Fingerprint

variable {n t : ℕ}

abbrev character (f : BooleanFunction n) (S : Finset (BitString n)) :=
  QGCT.Langlands.Arithmetic.walsh f S

def rest (n : ℕ) : Space n Bool := packet (fun _ => none) (fun _ => false)

theorem rest_norm (n : ℕ) : ‖rest n‖ = 1 := packet_unit ..

theorem tone_phase (b : Bool) : tone b = phaseSign b := by cases b <;> simp [tone,phaseSign,sign]

theorem parity_is_product (s : Plan n) (f : BooleanFunction n) (b : Bool) (t : ℕ) :
    tone (parity s f t b) = ∏ j ∈ range t, tone (value (s j) f b) := by
  induction t with
  | zero => simp [parity,tone,sign]
  | succ t ih => rw [parity,tone_xor,prod_range_succ,ih]

theorem cover (S : Finset (BitString n)) (ht : #S ≤ t) :
    ∃ y : Fin t → Option (BitString n), ∀ f : BooleanFunction n,
      ∏ j, tone ((y j).isSome && f ((y j).getD (origin n))) = character f S := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨Fin.append (fun i => some (e i).val) (fun _ => none),fun f => ?_⟩
  rw [Fin.prod_univ_add]
  simp [Fin.append_left,Fin.append_right,tone_phase,phaseSign]
  unfold character QGCT.Langlands.Arithmetic.walsh
  rw [← prod_coe_sort S]
  exact Fintype.prod_equiv e (fun i => phaseSign (f (e i))) (fun x => phaseSign (f x))
    fun _ => rfl

theorem phase_plan (S : Finset (BitString n)) (ht : #S ≤ t) :
    ∃ s : Plan n, ∀ f : BooleanFunction n,
      queryRun (initial s) (gates s) (bitOracle Bool f) t = character f S • rest n := by
  obtain ⟨y,hy⟩ := cover S ht
  let s : Plan n := fun j _ => if h : j < t then y ⟨j,h⟩ else none
  have he (f : BooleanFunction n) (b : Bool) : tone (parity s f t b) = character f S := by
    rw [parity_is_product,← hy,← Fin.prod_univ_eq_prod_range (fun j => tone (value (s j) f b))]
    apply prod_congr rfl
    intro i _
    simp [s,value,addr,i.isLt]
  refine ⟨s,fun f => ?_⟩
  rw [run,rest]
  apply PiLp.ext
  rintro ⟨⟨a,b⟩,c⟩
  rw [PiLp.smul_apply,packet_apply,packet_apply,he]
  simp [s,addr,tone,sign,smul_eq_mul,mul_ite,div_eq_mul_inv]

end Coherent.Fingerprint

end QGCT.Masking
