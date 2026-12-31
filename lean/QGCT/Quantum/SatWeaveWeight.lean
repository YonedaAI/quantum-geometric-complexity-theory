module

public import QGCT.Quantum.SatWeaveProjection

/-!
# Weighted literal count and binary length
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

variable {V I : Type}

def mass (F : CNF V) := (F.map fun D => D.length + 1).sum

lemma mass_append (F G : CNF V) : mass (F ++ G) = mass F + mass G := by
  simp [mass]

lemma mass_family [Fintype I] (f : I → Clause V) (h : ∀ i, (f i).length = k) :
    mass (univ.toList.map f) = Fintype.card I * (k+1) := by
  unfold mass
  rw [List.map_map,show (fun D : Clause V => D.length + 1) ∘ f = fun _ => k+1 by
    exact funext fun i => congrArg (·+1) (h i),List.map_const',List.sum_replicate,
    smul_eq_mul,length_toList,card_univ]

lemma clause_length {ρ : V → ℕ} (h : ∀ v, (ρ v).size ≤ k) (D : Clause V) :
    (clauseCode (D.relabel ρ)).length ≤ D.length * (2*(2*k+2)+1) := by
  have hu (l) (hl : l ∈ D.relabel ρ) : (literalCode l).length ≤ 2*k+2 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    simp only [literalCode,length_encProd,Encoding.encBool_apply,Encoding.encNat_apply,
      Nat.size_eq_bits_len,List.length_cons,List.length_nil]
    have : (Prod.map ρ id v).1.size ≤ k := h v.1
    omega
  simpa only [Clause.length_relabel] using SatTrace.bounded_code literalCode _ hu

lemma length_bound {ρ : V → ℕ} (h : ∀ v, (ρ v).size ≤ k) (F : CNF V) :
    (encCNF (CNF.relabel ρ F)).length ≤ (8*k+10) * mass F := by
  induction F with
  | nil => simp [CNF.relabel,mass,encCNF]
  | cons D F ih =>
    change (encList clauseCode (Clause.relabel ρ D :: CNF.relabel ρ F)).length ≤ _
    rw [encList_cons,List.length_append,length_delimit,
      show mass (D :: F) = D.length+1+mass F from rfl,Nat.mul_add]
    exact Nat.add_le_add (by nlinarith only [clause_length h D]) ih

namespace Schema

variable (S : Schema)

def budget :=
  2^S.c * 2 + S.b * 2 + 2^S.a * (S.a+2) + 2^S.z * (S.z+2) +
  2^S.c * 2^S.d * (S.d+2) + 16*S.b*S.p + 4*(2^S.a * 2^S.z)

lemma mass_static :
    mass S.static = 2^S.c * 2 + S.b * 2 + 2^S.a * (S.a+2) + 2^S.z * (S.z+2) +
      2^S.c * 2^S.d * (S.d+2) := by
  rw [static,mass_append,mass_append,mass_append,mass_append,
    mass_family (k:=1) _ (fun _ => rfl),mass_family (k:=1) _ (fun _ => rfl),
    mass_family (k:=S.a+1) _ (fun _ => by simp [imply]),
    mass_family (k:=S.z+1) _ (fun _ => by simp [imply]),
    mass_family (k:=S.d+1) _ (fun _ => by simp [imply])]
  simp [Word,Block,Low]

lemma mass_steps (Q : S.Source) : mass (S.steps Q) = 16*S.b*S.p := by
  rw [steps,mass_family (k:=3) _ (fun _ => rfl)]
  simp [Block,Slot]
  ring

lemma mass_demands (W : S.Table) : mass (S.demands W) = 4*(2^S.a * 2^S.z) := by
  rw [demands,mass_family (k:=3) _ (fun _ => rfl)]
  simp [Left,Right]
  ring

lemma size_bound (h : 32*2^S.c + (S.b*(S.p+1)+(2^S.a+2^S.z)) ≤ 2^k)
    (x : BitString (S.length m)) : (encCNF (S.formula x)).length ≤ (8*k+10)*S.budget := by
  refine (length_bound (S.code_size h) _).trans_eq ?_
  rw [clauses,mass_append,mass_append,mass_static,mass_steps,mass_demands,budget]

end Schema

end QGCT.Quantum.SatWeave
