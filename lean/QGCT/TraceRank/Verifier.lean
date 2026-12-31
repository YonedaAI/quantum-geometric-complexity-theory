module

public import QGCT.TraceRank.Control
public import QGCT.Masking.PositionCircuit

/-!
# A Boolean gate budget for the graph witness checker
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Masking.Positions (synthesis_eq_word)
variable {m : ℕ}

abbrev Input (m : ℕ) := BitString ((m*m+m*m)+(m+m))

def data (z : Input m) : BitString (m*m+m*m) := fun i => z (Fin.castAdd (m+m) i)
def payload (z : Input m) : BitString (m+m) := fun i => z (Fin.natAdd (m*m+m*m) i)
def hot (i j : Fin m) := decide (i = j)

def valid (i : Fin m) (z : Input m) : Bool :=
  decide (left (payload z) = hot i) && instanceTable (data z) (point i (right (payload z)))

def checker (z : Input m) : Bool := decide (∃ i : Fin m, valid i z = true)

theorem check_valid (x : BitString (m*m+m*m)) (i : Fin m) (w : BitString m) :
    checker (Fin.append x (Fin.append (hot i) w)) = instanceTable x (point i w) := by
  let z := Fin.append x (Fin.append (hot i) w)
  have hd : data z = x := funext (Fin.append_left _ _)
  have hp : payload z = Fin.append (hot i) w := funext (Fin.append_right _ _)
  have hl : left (payload z) = hot i := by rw [hp]; exact funext (Fin.append_left _ _)
  have hr : right (payload z) = w := by rw [hp]; exact funext (Fin.append_right _ _)
  have hi : Function.Injective (hot (m := m)) := by
    intro a b h
    simpa [hot] using congrFun h b
  change checker z = _
  apply Bool.eq_iff_iff.mpr
  simp [checker,valid,hd,hl,hr,hi.eq_iff]

theorem check_language (x : BitString (m*m+m*m)) :
    (∃ w : BitString (m+m), checker (Fin.append x w) = true) ↔ distinct x = true := by
  rw [← direct x]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨i,hi⟩ := of_decide_eq_true hw
    have hd : data (Fin.append x w) = x := funext (Fin.append_left _ _)
    have hh := (Bool.and_eq_true _ _).mp hi
    rw [hd] at hh
    exact ⟨_,hh.2⟩
  · rintro ⟨i,hi⟩
    induction i using WithBot.recBotCoe with
    | bot => simp [instanceTable,empty_root] at hi
    | coe p =>
      obtain ⟨⟨j,w⟩,rfl⟩ := toLex.surjective p
      exact ⟨Fin.append (hot j) (ofLex w), (check_valid x j (ofLex w)).trans hi⟩

theorem valid_cost (i : Fin m) :
    Synthesis interpretation (inputs _) {valid i} (m*2+1+((m*6+1)+(m*6+1)+4)+1) := by
  have hs : Synthesis interpretation (inputs _)
      {fun z : Input m => decide (left (payload z) = hot i)} (m*2+1) := by
    let f (j : Fin m) (z : Input m) := left (payload z) j
    have hf (j : Fin m) : f j ∈ inputs _ := ⟨_,rfl⟩
    have he := Synthesis.forall_mem univ
      (fun j => fun z => decide (f j z = hot i j)) (fun _ => 1)
      (fun j _ => Synthesis.literal (hf j) (hot i j))
    simpa [f,funext_iff] using he
  let l := fun z : Input m => block (left (data z)) i
  let r := fun z : Input m => block (right (data z)) i
  let t := fun z : Input m => right (payload z)
  have h₁ := synthesis_eq_word (s := inputs _) l t (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)
  have h₂ := synthesis_eq_word (s := inputs _) r t (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)
  refine (hs.and (h₁.xor h₂)).congr_iff fun z => ?_
  simp only [valid,instanceTable,test_point,l,r,t]

theorem checker_cost (m : ℕ) :
    complexity interpretation (single (checker (m := m))) ≤ m * (14*m + 9) + 1 := by
  have hs := Synthesis.exists_mem univ valid
    (fun _ : Fin m => m*2+1+((m*6+1)+(m*6+1)+4)+1) (fun i _ => valid_cost i)
  simp only [sum_const, card_univ,Fintype.card_fin,smul_eq_mul,mem_univ,true_and] at hs
  refine hs.complexity_le.trans ?_
  exact le_of_eq (by ring)
end QGCT.TraceRank
