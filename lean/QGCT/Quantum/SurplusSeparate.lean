module

public import QGCT.Quantum.SurplusSuccessors

/-!
# Excluding a shared pair of readers by asymmetry
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope

def Asymmetric (C : Circuit signature n 1) (E : Finset (Fin n)) :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∃ x y : BitString n,
    (∀ t, t ≠ i → t ≠ j → x t = y t) ∧ x i = y j ∧ x j = y i ∧
      traceAt C x (C.outputs 0) ≠ traceAt C y (C.outputs 0)

theorem asymmetric_hc {m : ℕ} {G : Circuit signature (m*m) 1} (hm : 30 ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m))) :
    Asymmetric G (arcInputs m) := by
  intro i hi j hj hij
  have h : (near {i,j}).card < (arcInputs m).card := by
    rw [card_arcInputs]
    exact (Shield.near_pair _ _).trans_lt
      (by rw [mul_comm 8];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  obtain ⟨l,hl,ho⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨w,_,he⟩ := Shield.test hi hj hl hij ho ∅ (fun _ => false)
    (by simpa [vertices] using hm)
  refine ⟨table i j l w true false false,table i j l w false true false,?_,?_,?_,?_⟩
  · intro t hti htj
    simp [table,hti,htj]
  · simp [table,hij.symm]
  · simp [table,hij.symm]
  intro e
  have eq := ((congrFun (hc _) 0).symm.trans e).trans (congrFun (hc _) 0)
  simp only [single_apply,he] at eq
  contradiction

structure Rigid (A : Finset (Gain C E)) : Prop extends Frame A where
  separate : Asymmetric C E

lemma Rigid.distinct (f : Rigid A) (a : Label A i) (d : Label A j) (hij : i ≠ j)
    (eg : Reads C i g) (dg : Reads C j g) (er : Reads C i r)
    (ds : Reads C j s) (hr : g ≠ r) (hs : g ≠ s) : r ≠ s := by
  intro h
  subst s
  obtain ⟨x,y,he,hx,hy,ho⟩ := f.separate _ a.mem _ d.mem hij
  have eq (k) (ei : Reads C i k) (ej : Reads C j k) :
      traceAt C x (.gate k) = traceAt C y (.gate k) := by
    have p := (a.open1 ei).binary.both ei ej (fun h => hij (Wire.input.inj h))
    rw [p.eval,p.eval,logic_comm]
    exact congrArg₂ _ hy hx
  have out (u : Fin n) : C.outputs 0 ≠ .input u := by
    intro e
    obtain ⟨v,_,hv,_⟩ := f.normal.shift g (a.open1 eg).binary.pos false
    have hne := hv.output
    rw [e] at hne
    exact hne (hv.inputs u)
  apply ho
  refine C.program.wire_induction (P:=fun w => w ≠ .input i → w ≠ .input j →
      traceAt C x w = traceAt C y w)
    (fun t hti htj => he t (fun e => hti (congrArg _ e)) (fun e => htj (congrArg _ e)))
    ?_ _ (out _) (out _)
  intro k ih _ _
  by_cases ek : k = g
  · subst k;exact eq g eg dg
  by_cases ek' : k = r
  · subst k;exact eq r er ds
  rw [traceAt,traceAt,C.program.trace_gate,C.program.trace_gate]
  apply congrArg
  funext z
  apply ih
  · intro e
    exact ek' ((f.double a eg er hr (mem_image.mpr ⟨_,mem_univ z,e⟩)).resolve_left ek)
  intro e
  exact ek' ((f.double d dg ds hs (mem_image.mpr ⟨_,mem_univ z,e⟩)).resolve_left ek)

end QGCT.Quantum.Surplus
