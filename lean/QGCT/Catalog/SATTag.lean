module

public import QGCT.Catalog.SATBarrier

/-!
# Encoding arbitrary payloads outside all unit-clause tests

A fixed pair of two-literal clauses defeats the signs certificate.
An additional clause can carry arbitrary bits without changing the
truth of the formula under a different fixed certificate.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

namespace Tag

variable {r : ℕ} {A E : Set (List Bool)}

def payload (r : ℕ) (w : List Bool) := List.replicate (r+1) false ++ w

def tagged (r : ℕ) (w : List Bool) : CNF ℕ :=
  [[(0,false),(1,false)],[(0,true),(1,true)],
    (2,true) :: (payload r w).map (fun b => (2,b))]

def embed (r : ℕ) (w : List Bool) := encCNF (tagged r w)

def restore (r : ℕ) (x : List Bool) :=
  (signs (cnfDecoder.decode x)).drop (5+(r+1))

def guard (x : List Bool) : Bool :=
  SAT.verifier (cnfDecoder.decode x,[false,true,false,true,true]) &&
    decide (5 < (signs (cnfDecoder.decode x)).length)

theorem tagged_poly (r : ℕ) : ComputableInPolyTime (tagged r) encBits encCNF := by
  unfold tagged payload encCNF
  fun_prop

theorem embed_poly (r : ℕ) : ComputableInPolyTime (embed r) encBits encBits :=
  (ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits)
    (encIn := encCNF) (fun _ => rfl)).comp (tagged_poly r)

theorem restore_poly (r : ℕ) : ComputableInPolyTime (restore r) encBits encBits := by
  have hs := signs_poly.comp cnfDecoder.computableInPolyTime
  unfold restore
  fun_prop

theorem guard_poly : ComputableInPolyTime guard encBits encBool := by
  have hs := signs_poly.comp cnfDecoder.computableInPolyTime
  unfold guard
  fun_prop

theorem tagged_signs (r : ℕ) (w : List Bool) :
    signs (tagged r w) = [false,false,true,true,true] ++ payload r w := by
  simp [signs,tagged,Function.comp_def]

@[simp] theorem restored (r : ℕ) (w : List Bool) : restore r (embed r w) = w := by
  rw [restore,embed,cnfDecoder.decode_enc,tagged_signs,payload,← List.append_assoc]
  have he : 5+(r+1) =
      ([false,false,true,true,true] ++ List.replicate (r+1) false).length := by simp; omega
  rw [he,List.drop_append_length]

theorem guard_embedded (r : ℕ) (w : List Bool) : guard (embed r w) = true := by
  rw [guard,embed,cnfDecoder.decode_enc,Bool.and_eq_true_iff,tagged_signs]
  refine ⟨rfl,decide_eq_true_iff.mpr ?_⟩
  simp [payload]

theorem embedded_missed (r : ℕ) (w : List Bool) : embed r w ∉ twin := by
  change SAT.verifier (cnfDecoder.decode (embed r w),signs (cnfDecoder.decode (embed r w))) ≠ true
  rw [embed,cnfDecoder.decode_enc,tagged_signs]
  change false ≠ true
  decide

theorem guard_sound {x : List Bool} (h : guard x = true) : x ∈ sat.language := by
  rw [sat_language]
  exact ⟨SAT.assignment _ [false,true,false,true,true],(Bool.and_eq_true_iff.mp h).1⟩

theorem guard_counter (i : ℕ) : guard (counter i) = false := by
  rw [guard,counter,cnfDecoder.decode_enc]
  have he : (signs (counterCNF i)).length = 5 := rfl
  simp [he]

theorem embed_long (r : ℕ) (w : List Bool) : r < (embed r w).length := by
  have hh := Prefix.decoded (embed r w)
  have hu (x : List Bool) : (cnfDecoder.decode x).vars.length =
      (signs (cnfDecoder.decode x)).length := by simp only [CNF.vars,signs,List.length_map]
  rw [hu,embed,cnfDecoder.decode_enc,tagged_signs,payload] at hh
  simp only [List.length_append,List.length_replicate] at hh
  unfold embed
  omega

end Tag

end QGCT.Catalog.Split
