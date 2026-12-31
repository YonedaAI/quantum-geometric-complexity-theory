module

public import QGCT.Masking.QueryCircuitCertificates

/-!
# Classical upper witnesses at arbitrary sets of addresses

For any forbidden class of at most 2^b tables, fixing any b+c
addresses suffices to reject the entire class and accept all but
a fraction 2^(-c) of uniform tables. At b+1 addresses some single
minterm is already a certificate of exclusion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Cslib.QueryComplexity Cslib.Circuits Filter
open scoped Classical

namespace Coherent.Table

open Interpolation Witness

variable {n N s k c : ℕ} (e : BitString n ≃ Fin N)
    {F : Finset (BooleanFunction n)} {S : Finset (BitString n)}

def matching (F : Finset (BooleanFunction n)) (S : Finset (BitString n)) :=
  F.biUnion fun f => cylinder f S

theorem match_iff {g : BooleanFunction n} :
    g ∈ matching F S ↔ ∃ f ∈ F, ∀ i ∈ S, g i = f i := by
  simp only [matching,mem_biUnion,mem_cylinder]

theorem match_card (hF : #F ≤ 2^k) (hS : k+c ≤ #S) :
    2^c * #(matching F S) ≤ 2^(2^n) := by
  have hh : #(matching F S) ≤ #F * 2^(#Sᶜ) := by
    apply card_biUnion_le.trans
    simp [cylinder_card]
  apply (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_right _ hF))).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := free_count S; omega)

def report (F : Finset (BooleanFunction n)) (S : Finset (BitString n)) : BooleanFunction N :=
  fun x => decide ((encode e).symm x ∉ matching F S)

theorem report_refuses {g : BooleanFunction n} (h : g ∈ F) (S : Finset (BitString n)) :
    report e F S (encode e g) = false := by
  have hh : g ∈ matching F S := match_iff.mpr ⟨g,h,fun _ _ => rfl⟩
  simp [report,hh]

theorem report_loss (hF : #F ≤ 2^k) (hS : k+c ≤ #S) :
    2^c * #{g | report e F S (encode e g) = false} ≤ 2^(2^n) := by
  have he : ({g | report e F S (encode e g) = false} : Finset _) = matching F S := by
    ext g
    simp [report]
  rw [he]
  exact match_card hF hS

theorem report_reads (F : Finset (BooleanFunction n)) (S : Finset (BitString n)) :
    DependsOn (report e F S) (↑(S.image e) : Set (Fin N)) := by
  intro x y h
  have hh (i) (hi : i ∈ S) : (encode e).symm x i = (encode e).symm y i :=
    h (e i) (mem_image_of_mem _ hi)
  have he : (encode e).symm x ∈ matching F S ↔ (encode e).symm y ∈ matching F S := by
    rw [match_iff,match_iff]
    exact ⟨fun ⟨f,hf,hf'⟩ => ⟨f,hf,fun i hi => (hh i hi).symm.trans (hf' i hi)⟩,
      fun ⟨f,hf,hf'⟩ => ⟨f,hf,fun i hi => (hh i hi).trans (hf' i hi)⟩⟩
  exact decide_eq_decide.mpr he.not

theorem hard_term (hF : #F ≤ 2^k) (hS : k < #S) :
    ∃ (R : BooleanFunction N) (g : BooleanFunction n),
      R (encode e g) = true ∧ (∀ f ∈ F, R (encode e f) = false) ∧
      certificateComplexityAt R (encode e g) ≤ #S ∧ size R ≤ 2*#S+1 := by
  have hh := match_card hF (c := 1) hS
  obtain ⟨g,hg⟩ := outside_exists (C := matching F S) (t := 0) (by
    have : 0 < 2^(2^n) := by positivity
    norm_num at hh ⊢
    omega)
  let w : Fin (#S) → Fin N := fun i => e (S.equivFin.symm i).val
  let y : BitString (#S) := fun i => g (S.equivFin.symm i).val
  let R : BooleanFunction N := fun x => decide ((fun i => x (w i)) = y)
  have hf (f : BooleanFunction n) : R (encode e f) = true ↔ ∀ i ∈ S, f i = g i := by
    simp only [R,decide_eq_true_eq,funext_iff,y,w,encode,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
    exact ⟨fun h i hi => by simpa using h (S.equivFin ⟨i,hi⟩),fun h j => h _ (S.equivFin.symm j).property⟩
  refine ⟨R,g,(hf g).mpr (fun _ _ => rfl),?_,?_,(Boolean.synthesis_minterm w y).complexity_le⟩
  · intro f hu
    exact Bool.eq_false_iff.mpr fun h => hg (match_iff.mpr ⟨f,hu,fun i hi => ((hf f).mp h i hi).symm⟩)
  have hi : IsCertificate R (encode e g) (S.image e) := by
    intro x hx
    have he : (fun i => x (w i)) = (fun i => (encode e g) (w i)) :=
      funext (fun i => hx _ (mem_image_of_mem _ (S.equivFin.symm i).property))
    unfold R
    rw [he]
  exact (certificateComplexityAt_le hi).trans card_image_le

theorem cloud_card (F : Finset (BooleanFunction n)) : #(cloud F) ≤ #F * 2^n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ F, 2^n := sum_le_sum (fun _ _ => card_image_le.trans_eq (by simp))
    _ = _ := by simp

theorem cloud_circuits_card (n s : ℕ) : #(cloud (circuits n s)) ≤ 2^bits n s := by
  rw [bits,pow_add]
  exact (cloud_card _).trans (Nat.mul_le_mul_right _ (circuits_card ..))

theorem hard_cylinder (h : bits n s < 2^n) :
    ∃ (R : BooleanFunction N) (g : BooleanFunction n),
      R (encode e g) = true ∧ Excludes e s R ∧
      (∀ f ∈ cloud (circuits n s), R (encode e f) = false) ∧
      certificateComplexityAt R (encode e g) ≤ bits n s+1 ∧
      size R ≤ 2*(bits n s+1)+1 := by
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (BitString n)))
    (show bits n s+1 ≤ _ by simpa [rows] using h)
  obtain ⟨R,g,hg,hR,hc,hu⟩ := hard_term e (cloud_circuits_card n s)
    (show bits n s < #S by omega)
  rw [he] at hc hu
  exact ⟨R,g,hg,fun f hf => hR f (own_cloud ((in_circuits f).mpr hf)),hR,hc,hu⟩

end Coherent.Table

end QGCT.Masking
