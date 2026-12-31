module

public import QGCT.Gap.IsolationCompiler
public import QGCT.Masking.Translation

/-!
# Binary gate complexity and free signs

Minimize the number of AND and OR operations in a
shared program. Input complements, output complements
and constants have cost zero in this measure.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {g : Wire r}

local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Masking (shift)

def Uses (f : Wire n) (b : ℕ) :=
  ∃ k, ∃ p : Program signature n k, f ∈ available interpretation p ∧ p.cost bcost = b

theorem has_cost (f : Wire n) : ∃ b, Uses f b := by
  obtain ⟨p,hp⟩ := poolCost_spec ({f} : Pool n)
  exact ⟨_,_,p,hp (Set.mem_singleton _),rfl⟩

def binarySize (f : Wire n) := Nat.find (has_cost f)

theorem optimum (f : Wire n) : Uses f (binarySize f) := Nat.find_spec _

theorem binary_le {p : Program signature n k} (hp : f ∈ available interpretation p) :
    binarySize f ≤ p.cost bcost := Nat.find_min' (has_cost f) ⟨_,p,hp,rfl⟩

theorem signed_lower (g : Wire r) : Lower g (binarySize g) := by
  intro Q hQ
  obtain ⟨_,p,hp,hb⟩ := compile hQ
  exact (binary_le hp).trans hb.le

theorem ordinary (f : Wire n) :
    binarySize f ≤ complexity interpretation (Cslib.Circuits.single f) := by
  apply le_complexity_iff.mpr
  intro C hC
  have hp : f ∈ available interpretation C.program :=
    ⟨C.outputs 0,funext fun a => congrFun (hC a) 0⟩
  have hs := C.program.cost_binaryCost_add_notCost
  have hn := C.program.cost_nonconstantCost_le
  change binarySize f ≤ C.size
  have hh := binary_le hp
  omega

theorem negated_le (f : Wire n) : binarySize (Bool.not ∘ f) ≤ binarySize f := by
  obtain ⟨_,p,hp,hc⟩ := optimum f
  obtain ⟨_,q,_,hq,hb⟩ := unary_free p hp Bool.not
  exact (binary_le hq).trans (hb.trans hc).le

theorem negated (f : Wire n) : binarySize (Bool.not ∘ f) = binarySize f := by
  apply le_antisymm (negated_le _)
  have hh := negated_le (Bool.not ∘ f)
  rwa [show Bool.not ∘ (Bool.not ∘ f) = f by funext a; simp] at hh

theorem translated_inputs (a : BitString n) (I : Finset (Fin n)) :
    ∃ m, ∃ q : Program signature n m, q.cost bcost = 0 ∧
      ∀ i ∈ I, source i ∘ shift a ∈ available interpretation q := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,.empty,rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨k,p,hp,ha⟩ := ih
    have hu : source i ∈ available interpretation p := ⟨.input i,rfl⟩
    obtain ⟨_,q,hq,hv,hb⟩ := unary_free p hu (fun b => b ^^ a i)
    refine ⟨_,q,hb.trans hp,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hv
    exact hq (ha _ hj)

theorem translate_program (a : BitString n) (p : Program signature n k) :
    ∃ m, ∃ q : Program signature n m, q.cost bcost = p.cost bcost ∧
      ∀ x ∈ available interpretation p, x ∘ shift a ∈ available interpretation q := by
  induction p with
  | empty =>
    obtain ⟨m,q,hq,hb⟩ := translated_inputs a univ
    refine ⟨m,q,hq,?_⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact hb _ (mem_univ i)
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    obtain ⟨m,q,hq,hb⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    obtain ⟨t,ht,hv,hw⟩ := Slices.Full.append q l.op (fun i => v i ∘ shift a)
      (fun i => hb _ ⟨l.wires i,rfl⟩)
    refine ⟨_,t,by rw [hw,hq,Program.cost_gate],?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hh
    · exact hv
    exact ht (hb _ hh)

theorem translated_le (a : BitString n) (f : Wire n) :
    binarySize (f ∘ shift a) ≤ binarySize f := by
  obtain ⟨_,p,hp,hc⟩ := optimum f
  obtain ⟨_,q,hq,hb⟩ := translate_program a p
  exact (binary_le (hb _ hp)).trans (hq.trans hc).le

theorem shift_cancel (a x : BitString n) : shift a (shift a x) = x := by
  funext i
  simp [shift]

theorem translated (a : BitString n) (f : Wire n) :
    binarySize (f ∘ shift a) = binarySize f := by
  refine le_antisymm (translated_le a f) ?_
  have hh := translated_le a (f ∘ shift a)
  rwa [show (f ∘ shift a) ∘ shift a = f by funext b; simp [shift_cancel]] at hh

end QGCT.Gap.PairTests.Isolation
