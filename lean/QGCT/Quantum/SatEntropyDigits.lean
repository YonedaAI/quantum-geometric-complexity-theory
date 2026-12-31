module

public import QGCT.Quantum.SatEntropyTop

/-!
# Packing independent name pairs into positive unit clauses

At index i both payloads lie in the interval from 256i+1 to 256i+256.
The first length chooses one of the 128 smaller values. The second
length is its reflection, keeping the total encoding cost fixed.
Their lengths alone identify the index and the side of each name.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n i j k p q : ℕ}

/-- A payload of p arbitrary bits. The leading bit of the name is one. -/
abbrev Key (p : ℕ) := Fin (2^p)

def value (u : Key p) : ℕ := 2^p + u.val

lemma value_size (u : Key p) : (value u).size = p+1 := by
  have hu := u.isLt
  have hl : p < (value u).size := Nat.lt_size.mpr (Nat.le_add_right _ _)
  have hh : (value u).size ≤ p+1 := by
    rw [Nat.size_le,value,pow_succ]
    omega
  omega

lemma value_len {u : Key p} {v : Key q} (h : value u = value v) : p=q := by
  simpa only [value_size, Nat.succ.injEq] using congrArg Nat.size h

lemma value_inj : Injective (@value p) := fun _ _ h => Fin.ext (Nat.add_left_cancel h)

lemma value_large (hp : 1 ≤ p) (u : Key p) : 2 ≤ value u :=
  (show 2 ≤ 2^p by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans
    (Nat.le_add_right _ _)

def unitRow (v : ℕ) : CNF ℕ := [[(v,true)]]

lemma row_length (u : Key p) : (encCNF (unitRow (value u))).length = 8*p+19 := by
  simp [unitRow,encCNF,Encoding.encNat_apply,Nat.size_eq_bits_len,value_size]
  omega

def loLen (i : ℕ) (t : Fin 128) : ℕ := 256*i+1+t.val

def hiLen (i : ℕ) (t : Fin 128) : ℕ := 256*i+256-t.val

lemma lengths (i : ℕ) (t : Fin 128) : loLen i t + hiLen i t = 512*i+257 := by
  unfold loLen hiLen
  omega

abbrev Digit (i : ℕ) := Σ t : Fin 128, Key (loLen i t) × Key (hiLen i t)

def loVal (z : Digit i) := value z.2.1

def hiVal (z : Digit i) := value z.2.2

lemma digit_card (i : ℕ) : Fintype.card (Digit i) = 2^(512*i+264) := by
  simp only [Digit,Key,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,← pow_add,lengths]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    show 512*i+264=512*i+257+7 by omega,pow_add 2 (512*i+257) 7,mul_comm]
  rfl

lemma digit_index {z : Digit i} {w : Digit j}
    (h : loVal z = loVal w ∨ hiVal z = hiVal w) : i=j := by
  rcases h with h|h
  · have hv := value_len h
    unfold loLen at hv
    omega
  have hv := value_len h
  unfold hiLen at hv
  omega

lemma digit_disjoint (z : Digit i) (w : Digit j) : loVal z ≠ hiVal w := by
  intro h
  have hv := value_len h
  unfold loLen hiLen at hv
  rcases le_or_gt i j <;> omega

lemma digit_inj {z w : Digit i} (hl : loVal z = loVal w) (hh : hiVal z = hiVal w) : z=w := by
  obtain ⟨s,a,b⟩ := z
  obtain ⟨t,c,d⟩ := w
  have he := value_len hl
  change loLen i s = loLen i t at he
  unfold loLen at he
  have h : s=t := Fin.ext (by omega)
  subst t
  have ha : a=c := value_inj hl
  have hb : b=d := value_inj hh
  rw [ha,hb]

abbrev Label (k d : ℕ) := ((i : Fin k) → Digit i.val) × Key d

theorem label_card (k d : ℕ) : Fintype.card (Label k d) = 2^(256*k^2 + 8*k + d) := by
  have he : (∑ i : Fin k, (512*i.val+264)) = 256*k^2+8*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih]
      ring
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_fin]
  simp only [digit_card]
  rw [prod_pow_eq_pow_sum,← pow_add,he]

def chunk (z : Digit i) : CNF ℕ := unitRow (loVal z) ++ unitRow (hiVal z)

def fields (z : Label k d) : CNF ℕ := (List.ofFn fun i : Fin k => chunk (z.1 i)).flatten

def assembly (a m : ℕ) (z : Label k d) : CNF ℕ :=
  fields z ++ unitRow (value z.2) ++ padding a m

lemma chunk_cost (z : Digit i) : (encCNF (chunk z)).length = 4096*i+2094 := by
  rw [chunk,concat,List.length_append,loVal,hiVal,row_length,row_length]
  have he := lengths i z.1
  omega

lemma flatten_cost (l : List (CNF ℕ)) :
    (encCNF l.flatten).length = (l.map fun F => (encCNF F).length).sum := by
  induction l with
  | nil => rfl
  | cons F l ih => rw [List.flatten_cons,concat,List.length_append,ih,List.map_cons,List.sum_cons]

lemma fields_cost (z : Label k d) : (encCNF (fields z)).length = 2048*k^2+46*k := by
  have he : (∑ i : Fin k, (4096*i.val+2094)) = 2048*k^2+46*k := by
    clear z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih]
      ring
  rw [fields,flatten_cost,List.map_ofFn,List.sum_ofFn]
  simpa only [Function.comp_apply,chunk_cost] using he

lemma assembly_cost (a m : ℕ) (z : Label k d) :
    (encCNF (assembly a m z)).length =
      2048*k^2+46*k+(8*d+19)+(encCNF (padding a m)).length := by
  rw [assembly,concat,concat,List.length_append,List.length_append,fields_cost,row_length]

lemma row_mem {c : List (ℕ × Bool)} {a m : ℕ} {z : Label k d} :
    c ∈ assembly a m z ↔ ((∃ i, c = [(loVal (z.1 i),true)] ∨ c = [(hiVal (z.1 i),true)]) ∨
      c = [(value z.2,true)]) ∨ c ∈ padding a m := by
  simp [assembly,fields,List.mem_flatten,List.mem_ofFn,chunk,unitRow,or_assoc]

lemma assembly_positive (a m : ℕ) (z : Label k d) :
    Units (assembly a m z) ∧ assembly a m z ∈ SAT := by
  have h : ∀ c ∈ assembly a m z, ∃ v, c = [(v,true)] := by
    intro c hc
    rcases row_mem.mp hc with (⟨_,rfl|rfl⟩|rfl)|hm
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    simp only [padding,List.mem_append,List.mem_replicate] at hm
    rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨_,rfl⟩
  constructor
  · intro c hc
    obtain ⟨_,rfl⟩ := h c hc
    rfl
  refine ⟨fun _ => true,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨_,rfl⟩ := h c hc
  simp

end QGCT.Quantum.SatEntropy
