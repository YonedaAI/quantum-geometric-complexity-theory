module

public import QGCT.Deletion.Outvotes
public import QGCT.Sight.Counting

/-!
# Fresh variable indices for every raw SAT word
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

/-- Nested framing controls the variable names even for noncanonical inputs. -/
theorem frame_le {x w : Word} (h : w ∈ frames x) : w.length ≤ x.length := by
  have hw : w.length ≤ ((frames x).map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  have := sizes x
  omega

theorem fresh {x : Word} {v : ℕ} (h : v ∈ (formula x).vars) : v < 2^x.length := by
  rw [CNF.vars,parse] at h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,ha,hl⟩ := List.mem_flatten.mp hl
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
  change ofBits (undelimit s) < _
  rw [← Nat.size_le,← Nat.size_eq_bits_len,←Encoding.encNat_apply]
  apply (length_encNat_ofBits_le _).trans
  have := length_undelimit_add_dropDelimited_le s
  have hh := frame_le hw
  have ht := frame_le hs
  omega

def pin (m j i : ℕ) : Clause ℕ := [(2^m+i,j.testBit i)]
def locks (m j : ℕ) : CNF ℕ := (List.range m).map (pin m j)
def tag (x : Word) (j : ℕ) := encCNF (locks x.length j) ++ x

theorem read_prefix (φ : CNF ℕ) (x : Word) :
    formula (encCNF φ ++ x) = φ ++ formula x := by
  induction φ with
  | nil => exact rfl
  | cons C φ ih =>
    let L := Decoder.pair Decoder.nat Decoder.bool
    rw [encCNF,encList_cons,List.append_assoc,List.cons_append,←ih]
    change (frames _).map (Decoder.list L).decode = _
    rw [frames_delimit_append,List.map_cons,(Decoder.list L).decode_enc]
    rfl

theorem read_tag (x : Word) (j : ℕ) :
    formula (tag x j) = locks x.length j ++ formula x := read_prefix _ _

theorem locks_eval (m j : ℕ) (τ : ℕ → Bool) :
    (locks m j).eval τ = true ↔ ∀ i < m, τ (2^m+i) = j.testBit i := by
  rw [CNF.eval_eq_true_iff]
  simp [locks,pin,Clause.eval,Literal.eval]
end QGCT.Relay
