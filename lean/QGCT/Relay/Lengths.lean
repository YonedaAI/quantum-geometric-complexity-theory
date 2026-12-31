module

public import QGCT.Relay.Packing
public import QGCT.Catalog.SATCells

/-!
# Common exact length of fresh-variable copies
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

def width (m : ℕ) := m * (8*m+19) + m

def field (m j i : ℕ) : Word :=
  delimit (delimit (delimit (BitString.lowBits m i ++ [true]) ++ [j.testBit i]))

theorem field_eq {i m : ℕ} (hi : i < m) (j : ℕ) :
    encCNF [pin m j i] = field m j i := by
  let a : Catalog.Split.Name m := ⟨i, hi.trans Nat.lt_two_pow_self⟩
  have he : encNat (2^m+i) = BitString.lowBits m i ++ [true] := Catalog.Split.encoded a
  simp only [encCNF,pin,Encoding.encList_singleton,Encoding.encProd_apply,he]
  rfl

theorem fields (m j : ℕ) :
    encCNF (locks m j) = (List.range m).flatMap (field m j) := by
  suffices ∀ s : List ℕ, (∀ i ∈ s, i < m) →
      encCNF (s.map (pin m j)) = s.flatMap (field m j) from this _ (by simp)
  intro s hs
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.map_cons,←List.singleton_append,Catalog.Split.concat,
      field_eq (hs i List.mem_cons_self) j,ih (fun k hk => hs k (List.mem_cons_of_mem i hk))]
    rfl

theorem field_length (m j i : ℕ) : (field m j i).length = 8*m+19 := by
  rw [field,Catalog.Split.framed]
  simp

theorem tag_length (x : Word) (j : ℕ) : (tag x j).length = width x.length := by
  have he (m : ℕ) (s : List ℕ) : (s.flatMap (field m j)).length = s.length * (8*m+19) := by
    induction s with
    | nil => simp
    | cons i s ih => rw [List.flatMap_cons,List.length_append,field_length,ih,List.length_cons,
        add_mul,one_mul,add_comm]
  rw [tag,List.length_append,fields,he,List.length_range,width]

theorem bound (m : ℕ) : m ≤ width m ∧ width m + 1 ≤ 20*(m+1)^2 := by
  unfold width
  constructor
  · omega
  nlinarith
end QGCT.Relay
