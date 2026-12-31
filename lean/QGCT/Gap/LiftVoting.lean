module

public import QGCT.Gap.LiftDecoder

/-!
# A list of votes with tally exactly the weighted score

All occurrences of a bit can read the very same input wire. The
weights sum to twice the middle threshold. One further vote, which
depends on the value of the embedded function, resolves any tie.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting

variable {k r n : ℕ}

theorem tally_append (u v : List (BooleanFunction n)) (x : BitString n) :
    tally (u ++ v) x = tally u x + tally v x := by
  simp only [tally_sum,List.map_append,List.sum_append]

theorem tally_replicate (t : ℕ) (f : BooleanFunction n) (x : BitString n) :
    tally (List.replicate t f) x = t * (f x).toNat := by
  rw [tally_sum,List.map_replicate,List.sum_replicate,smul_eq_mul]

def bank : (r : ℕ) → (Fin r → BooleanFunction n) → List (BooleanFunction n)
  | 0,_ => []
  | r+1,v => let u := bank r (fun i => v i.succ); v 0 :: (u ++ u)

theorem bank_tally (v : Fin r → BooleanFunction n) (x : BitString n) :
    tally (bank r v) x = value r (fun i => v i x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [bank,tally,tally_append,ih,value,two_mul]
    rfl

theorem bank_length (v : Fin r → BooleanFunction n) :
    (bank r v).length = halfway r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [bank,List.length_cons,List.length_append,ih,halfway,pow_succ]
    have h : 0 < 2^r := by positivity
    omega

theorem bank_wires (v : Fin r → BooleanFunction n) : wires (bank r v) ⊆ Set.range v := by
  induction r with
  | zero => simp [bank,wires]
  | succ r ih =>
    intro f h
    simp only [wires,bank,Set.mem_ofPred_eq,List.mem_cons,List.mem_append,or_self] at h
    rcases h with rfl | h
    · exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := ih (fun i => v i.succ) h
    exact ⟨i.succ,hi⟩

def scoreVotes (φ : BitString n → Room k r) : List (BooleanFunction n) :=
  List.ofFn (fun i x => data (φ x) i) ++
  bank r (fun i x => extra (φ x) i) ++
  ((fun x => flags (φ x) 0) :: (fun x => flags (φ x) 1) ::
      List.replicate (load k r) (fun x => flags (φ x) 2))

theorem scoreVotes_tally (φ : BitString n → Room k r) (x : BitString n) :
    tally (scoreVotes φ) x = score (φ x) := by
  rw [scoreVotes,tally_append,tally_append,tally_weight,bank_tally,tally,tally,tally_replicate]
  simp only [score,add_assoc]

theorem scoreVotes_length (hr : k+4 ≤ 2^r) (φ : BitString n → Room k r) :
    (scoreVotes φ).length = 2*halfway r := by
  simp only [scoreVotes,List.length_cons,List.length_replicate,List.length_append,List.length_ofFn,
    bank_length]
  have h := balance hr
  omega

theorem scoreVotes_wires (φ : BitString n → Room k r) :
    wires (scoreVotes φ) ⊆ coordinates φ := by
  intro f h
  simp only [wires,scoreVotes,Set.mem_ofPred_eq,List.mem_append,List.mem_cons,
    List.mem_ofFn,List.mem_replicate] at h
  rcases h with ((⟨i,rfl⟩ | h) | rfl | rfl | ⟨_,rfl⟩)
  · exact ⟨i.castAdd (r+3),rfl⟩
  · obtain ⟨i,rfl⟩ := bank_wires _ h
    exact ⟨Fin.natAdd k (i.castAdd 3),rfl⟩
  · exact ⟨Fin.natAdd k (Fin.natAdd r (0 : Fin 3)),rfl⟩
  · exact ⟨Fin.natAdd k (Fin.natAdd r (1 : Fin 3)),rfl⟩
  exact ⟨Fin.natAdd k (Fin.natAdd r (2 : Fin 3)),rfl⟩


end QGCT.Gap.Slices.Lift
