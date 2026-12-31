module

public import QGCT.Gap.PairTests
public import Cslib.Computability.Circuit.Simulation

/-!
# From actual programs to normalized acyclic presentations

Only distinct nonconstant normalized functions need nodes.
Every new node has two distinct parents and can be charged
to an AND or OR gate in the supplied program.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {x y z f : Wire n} {i j : Fin n} {D : BitString n → Prop}
variable {P : Scheme D} {S T : Pool n}

def Valid (D : BitString n → Prop) (o : Op) (v : Fin (signature.Arity o) → Wire n) :=
  ∀ a b, D a → D b → drop a b (normalize (applyGate o v)) →
    ∃ i, drop a b (normalize (v i))

def Checks (D : BitString n → Prop) : {k : ℕ} → Program signature n k → Prop
  | _, .empty => True
  | _, .gate p l => Checks D p ∧
    Valid D l.op (fun i => p.wireFunction interpretation (l.wires i))

def Seen (P : Scheme D) (v : Wire n) :=
  normalize v = (fun _ => false) ∨ normalize v ∈ P.all

def Record (D : BitString n → Prop) (S : Pool n) (k : ℕ) :=
  ∃ P : Scheme D, (∀ x ∈ S, Seen P x) ∧ P.gates.card ≤ k

theorem Record.shrink (h : Record D S k) (hs : T ⊆ S) : Record D T k := by
  obtain ⟨P,hp,hc⟩ := h
  exact ⟨P,fun _ ht => hp _ (hs ht),hc⟩

theorem unary (h : ∀ a b, normalize z a ≠ normalize z b → normalize x a ≠ normalize x b)
    (hz : normalize z ≠ fun _ => false) : normalize z = normalize x := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hz
  have he := h c (ground n) (by simpa using hc)
  simp only [normalized] at he
  funext a
  by_cases ha : normalize z a = false
  · have hx := h c a (by rw [ha]; exact hc)
    exact ha.trans (by revert he hx; cases normalize x c <;> cases normalize x a <;> simp)
  have hx := h a (ground n) (by simpa using ha)
  simp only [normalized] at hx
  exact (Bool.eq_true_of_not_eq_false ha).trans (Bool.eq_true_of_not_eq_false hx).symm

theorem Record.binary (h : Record D S k) (hx : x ∈ S) (hy : y ∈ S)
    (hd : Depends (normalize z) (normalize x) (normalize y))
    (ht : Pass D (normalize z) (normalize x) (normalize y))
    (hl : Stops (normalize z) (normalize x)) (hr : Stops (normalize z) (normalize y)) : Record D (insert z S) (k+1) := by
  obtain ⟨P,hp,hc⟩ := h
  by_cases he : Seen P z
  · exact ⟨P,fun _ hu => (Set.mem_insert_iff.mp hu).elim (fun h => h.symm ▸ he) (hp _),by omega⟩
  have hn : normalize z ∉ P.all := fun hm => he (Or.inr hm)
  have hz : normalize z ≠ fun _ => false := fun h => he (Or.inl h)
  have hu (v) (hv : v ∈ S) : ¬ ∀ a b, normalize z a ≠ normalize z b → normalize v a ≠ normalize v b := by
    intro hf
    apply he
    unfold Seen
    rw [unary hf hz]
    exact hp _ hv
  have hv : normalize x ∈ P.all := (hp x hx).resolve_left fun h =>
    hu y hy (fun a b he => (hd a b he).resolve_left (by rw [h]; simp))
  have hw : normalize y ∈ P.all := (hp y hy).resolve_left fun h =>
    hu x hx (fun a b he => (hd a b he).resolve_right (by rw [h]; simp))
  have hne : normalize x ≠ normalize y := fun h => hu y hy (fun a b he => by
    have := hd a b he
    rw [h] at this
    exact or_self_iff.mp this)
  obtain ⟨Q,hq,hh⟩ := P.add_node hv hw hne hn ⟨fun _ => normalized z,hd,ht,hl,hr⟩
  refine ⟨Q,fun f hf => ?_,by omega⟩
  unfold Seen
  rw [hq]
  rcases Set.mem_insert_iff.mp hf with rfl|hf
  · exact Or.inr (mem_insert_self _ _)
  exact (hp _ hf).imp_right mem_insert_of_mem

theorem depends_normalize (h : Depends z x y) :
    Depends (normalize z) (normalize x) (normalize y) := by
  intro a b
  simpa [normalize] using h a b

theorem pair_valid {v : Fin 2 → Wire n}
    (h : ∀ a b, D a → D b → drop a b (normalize z) → ∃ i, drop a b (normalize (v i))) :
    Pass D (normalize z) (normalize (v 0)) (normalize (v 1)) := by
  intro a b ha hb he
  obtain ⟨i,hi⟩ := h a b ha hb he
  fin_cases i
  · exact Or.inl hi
  exact Or.inr hi

theorem Stops.normalize (h : Stops z x) :
    Stops (PairTests.normalize z) (PairTests.normalize x) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b ^^ x (ground n),?_⟩
  intro a c ha hc
  simp only [PairTests.normalize,Bool.xor_left_inj] at ha hc ⊢
  exact hb a c ha hc

theorem Record.gate (h : Record D S k) (o : Op) (v : Fin (signature.Arity o) → Wire n)
    (hv : ∀ i, v i ∈ S) (ho : Valid D o v) :
    Record D (insert (applyGate o v) S) (k+binaryCost o) := by
  cases o with
  | and =>
    refine h.binary (hv 0) (hv 1) (depends_normalize ?_) (pair_valid ho)
      (Stops.normalize ⟨false,?_⟩) (Stops.normalize ⟨false,?_⟩)
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.and hn.1 hn.2)
    all_goals
      intro a b ha hb
      change (v 0 a && v 1 a) = (v 0 b && v 1 b)
      simp [ha,hb]
  | or =>
    refine h.binary (hv 0) (hv 1) (depends_normalize ?_) (pair_valid ho)
      (Stops.normalize ⟨true,?_⟩) (Stops.normalize ⟨true,?_⟩)
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ Bool.or hn.1 hn.2)
    all_goals
      intro a b ha hb
      change (v 0 a || v 1 a) = (v 0 b || v 1 b)
      simp [ha,hb]
  | const b =>
    obtain ⟨P,hp,hc⟩ := h
    refine ⟨P,fun f hf => ?_,hc⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact Or.inl (by funext a; change (b ^^ b) = false; simp)
    exact hp _ hf
  | not =>
    obtain ⟨P,hp,hc⟩ := h
    refine ⟨P,fun f hf => ?_,hc⟩
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · have he : normalize (applyGate Op.not v) = normalize (v 0) := by
        funext a
        change ((!v 0 a) ^^ (!v 0 (ground n))) = (v 0 a ^^ v 0 (ground n))
        simp
      unfold Seen
      rw [he]
      exact hp _ (hv 0)
    exact hp _ hf

theorem available_step (p : Program signature n k) (l : Line signature n k) :
    available interpretation (p.gate l) ⊆
      insert (applyGate l.op (fun i => p.wireFunction interpretation (l.wires i)))
        (available interpretation p) := by
  rintro _ ⟨w,rfl⟩
  cases w with
  | input i => exact Set.mem_insert_of_mem _ ⟨.input i,rfl⟩
  | gate i =>
    induction i using Fin.lastCases with
    | last =>
      apply Set.mem_insert_iff.mpr
      left
      rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
      rfl
    | cast j =>
      exact Set.mem_insert_of_mem _ ⟨.gate j, by rw [Program.wireFunction_gate,
        Program.wireFunction_gate, Program.gateFunction_gate_castSucc]⟩


theorem record (p : Program signature n k) (h : Checks D p) :
    Record D (available interpretation p) (p.cost binaryCost) := by
  induction p with
  | empty =>
    refine ⟨Net.empty _ _,?_,le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i =>
      right
      change normalize (source i) ∈ _
      rw [normalized_input]
      exact Net.inp _ (mem_base.mpr ⟨i,rfl⟩)
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    exact ((ih h.1).gate l.op _ (fun i => ⟨l.wires i,rfl⟩) h.2).shrink (available_step p l)

theorem binary_upper (p : Program signature n k) : p.cost binaryCost ≤ k := by
  induction p with
  | empty => rfl
  | gate p l ih => exact Nat.add_le_add ih (show binaryCost l.op ≤ 1 by
      cases l.op <;> simp [binaryCost])

theorem presentation (p : Program signature n k) (h : Checks D p)
    (hf : f ∈ available interpretation p) (hn : normalize f ≠ fun _ => false)
    (ha : AllInputs (normalize f)) (hi : normalize f ∉ base n) :
    ∃ P : Scheme D, P.Used (normalize f) ∧ P.gates.card ≤ p.cost binaryCost := by
  obtain ⟨P,hp,hc⟩ := record p h
  obtain ⟨Q,hq,hh⟩ := P.trim ((hp _ hf).resolve_left hn)
  exact ⟨Q,used hq ha hi,hh.trans hc⟩

end QGCT.Gap.PairTests
