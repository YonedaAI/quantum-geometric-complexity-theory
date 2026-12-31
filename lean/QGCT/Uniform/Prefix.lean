module

public import QGCT.Uniform.Directed
public import QGCT.Uniform.Detector
public import CslibFrontier.Computability.Complexity.Classes.TFNP.SearchToDecision
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

/-!
# Constant-length sectors of the standard verifier prefix problem

We pad using a third, ignored component of a product. This makes the
length of a query independent of how much of the certificate is fixed.
Membership on ill-formed encodings is immaterial.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM

namespace QGCT.Uniform.Level

abbrev queryEnc := encProd encBits (encProd encBits encBits)
abbrev pairsEnc := encProd encBits encBits

variable (D : Description)

def budget (x : Word) := D.length.eval x.length
def rel := verifierSearch encBits D.length D.check

theorem rel_length {x w : Word} (h : rel D x w) : w.length = budget D x := h.1

theorem domain (x : Word) : x ∈ D.language ↔ x ∈ searchDomain (rel D) := D.accepts x

theorem budget_poly : ComputableInPolyTime (budget D) encBits encUnary := by
  unfold budget
  fun_prop

def tag (z : Word × Word) := queryEnc (z.1,z.2,List.replicate
  (2 * (budget D z.1 - z.2.length)) false)

def width (x : Word) := 2*x.length + 2*budget D x + 2

theorem length_tag {x u : Word} (h : u.length ≤ budget D x) :
    (tag D (x,u)).length = width D x := by
  simp only [tag,queryEnc,length_encProd,Turing.MultiTapeTM.encBits_apply,List.length_replicate,width]
  omega

theorem tag_poly : ComputableInPolyTime (tag D) pairsEnc encBits := by
  have hb := budget_poly D
  have he : ComputableInPolyTime queryEnc queryEnc encBits :=
    .of_eq (fun _ => rfl)
  have hv : ComputableInPolyTime (fun z : Word × Word =>
      (z.1,z.2,List.replicate (2 * (budget D z.1 - z.2.length)) false)) pairsEnc queryEnc := by
    unfold pairsEnc queryEnc
    polytime
  exact he.comp hv

structure Lift where
  verifier : Description
  extension : ∀ x u : Word, tag D (x,u) ∈ verifier.language ↔ ∃ v, rel D x (u ++ v)

theorem exists_lift : Nonempty (Lift D) := by
  have hp : searchDomain (prefixSearch (rel D)) ∈ NP pairsEnc :=
    searchDomain_mem_NP (prefixSearch_mem_FNP (verifierSearch_mem_FNP D.efficient))
  let proj : Word × Word × Word → Word × Word := fun z => (z.1,z.2.1)
  let A := proj ⁻¹' searchDomain (prefixSearch (rel D))
  have hr : PolyTimeReducible queryEnc pairsEnc A (searchDomain (prefixSearch (rel D))) :=
    ⟨proj,by unfold proj queryEnc pairsEnc; polytime,fun _ => Iff.rfl⟩
  have hA : A ∈ SigmaP 1 queryEnc := by rw [SigmaP_one]; exact hr.mem_NP hp
  obtain ⟨B,hB,h⟩ := exists_mem_SigmaP_encBits_preimage hA
  rw [SigmaP_one] at hB
  obtain ⟨E,rfl⟩ := (Description.mem_NP_iff B).mp hB
  refine ⟨⟨E,fun x u => ?_⟩⟩
  change (x,u,List.replicate (2 * (budget D x - u.length)) false) ∈
    queryEnc ⁻¹' E.language ↔ _
  rw [h]
  rfl

end QGCT.Uniform.Level
