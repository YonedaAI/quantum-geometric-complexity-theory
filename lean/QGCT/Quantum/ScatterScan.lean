module

public import QGCT.Quantum.ScatterRetain

/-!
# A second test activated by two high-degree controls

The roles of the six poles and the degrees of all ordinary vertices
ensure that the original three-variable programs cannot activate this
test. The additional tests depend on fixed coordinate permutations.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

open QGCT.Quantum.Panel

variable {x y : BitString (m*m)} {k l : Fin 16}

namespace Blocks

variable (B : Blocks m)

def anchor (i : Fin 20) := B.slot (i,19)
def sink (i : Fin 20) := B.slot (i,18)
def select (i : Fin 20) (k : Fin 16) := B.slot (i,k.castLE (by decide))

@[simp] lemma anchor_mem (i : Fin 20) : B.anchor i ∈ B.spare i := B.in_spare i _
@[simp] lemma sink_mem (i : Fin 20) : B.sink i ∈ B.spare i := B.in_spare i _
@[simp] lemma select_mem (i : Fin 20) (k : Fin 16) :
    B.select i k ∈ B.spare i := B.in_spare i _

lemma anchor_inj : Function.Injective B.anchor :=
  fun _ _ h => congrArg Prod.fst (B.slot.injective h)

lemma select_inj (i : Fin 20) : Function.Injective (B.select i) := by
  intro k l h
  exact Fin.ext (congrArg (fun e => (e.2:Fin 20).val) (B.slot.injective h))

lemma anchor_ne (i j : Fin 20) (k : Fin 16) : B.anchor i ≠ B.select j k := by
  intro h
  have he : 19 = k.val := congrArg (fun e => (e.2:Fin 20).val) (B.slot.injective h)
  omega

lemma sink_ne (i j : Fin 20) (k : Fin 16) : B.sink i ≠ B.select j k := by
  intro h
  have he : 18 = k.val := congrArg (fun e => (e.2:Fin 20).val) (B.slot.injective h)
  omega

lemma anchor_sink (i : Fin 20) : B.anchor i ≠ B.sink i :=
  fun h => (by decide : (19 : Fin 20) ≠ 18) (congrArg Prod.snd (B.slot.injective h))

def sample (i : Fin 20) (k : Fin 16) : BooleanFunction (m*m) :=
  fun x => decide (∃ a ∈ (univ : Finset (B.Point i)), (x a.val && x (B.perms i k a).val) = true)

def mode (i : Fin 20) (k : Fin 16) : BooleanFunction (m*m) :=
  fun x => (reaches false (some 5) (B.anchor i) x && reaches false (some 5) (B.select i k) x) &&
    B.sample i k x

def scan : BooleanFunction (m*m) :=
  fun x => decide (∃ p ∈ (univ : Finset (Fin 20 × Fin 16)), B.mode p.1 p.2 x = true)

def predicate : BooleanFunction (m*m) :=
  fun x => accept m x || (positive m x && (B.scan x || B.scan (reverse x)))

lemma sample_iff : B.sample i k x = true ↔
    ∃ a : B.Point i, x a.val = true ∧ x (B.perms i k a).val = true := by simp [sample]

lemma scan_iff : B.scan x = true ↔
    ∃ i k, reaches false (some 5) (B.anchor i) x = true ∧
      reaches false (some 5) (B.select i k) x = true ∧ B.sample i k x = true := by
  simp [scan,mode,and_assoc]

lemma low (h : ∀ a b, reaches false (some 5) a x = true →
    reaches false (some 5) b x = true → a = b) : B.scan x = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨i,k,ha,hb,_⟩ := B.scan_iff.mp he
  exact B.anchor_ne i i k (h _ _ ha hb)

lemma test_off (h : ∀ r : Fin 6, r.val ≤ 2 → ∀ a, hub r a x ≠ true) : test m x = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have no (r s : Fin 6) (hr : r.val ≤ 2) : readArc r s x ≠ true := by
    intro ht
    obtain ⟨_,hv,_⟩ := read_iff.mp ht
    obtain ⟨a,_,ha,_⟩ := label_iff.mp hv
    exact h r hr a ha
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).2 with ht|ht
  · exact no 0 1 (by decide) (Bool.and_eq_true_iff.mp ht).1
  exact no 2 3 (by decide) ht

end Blocks

lemma high (hm : 11 ≤ m) : reaches false (some 5) v x = true ↔
    m-6 ≤ (neighbors false v x).card := by simp [reaches,threshold]; omega

end QGCT.Quantum.Scatter
