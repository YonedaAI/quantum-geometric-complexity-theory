module

public import QGCT.Cycles.SatCloudShort

/-!
# A binary representation with one data bit per address digit

Use a unary quotient and remainder for word lengths, then retain the
payload verbatim. The two levels of list markers distinguish empty
clauses and empty formulas. Prefix separation is proved directly.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

namespace Summary
variable {w u v z : Word} {A B : CNF ℕ} {C D : Clause ℕ} {τ : ℕ → Bool}

def SeparatedCode {α : Type*} (g : α → Word) :=
  ∀ x y : α, ∀ u v : Word, g x ++ u = g y ++ v → x=y ∧ u=v

def unary (k : ℕ) := List.replicate k true ++ [false]

theorem unary_code : SeparatedCode unary := by
  intro x
  induction x with
  | zero =>
    intro y u v h
    cases y with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ y => simp [unary,List.replicate_succ] at h
  | succ x ih =>
    intro y u v h
    cases y with
    | zero => simp [unary,List.replicate_succ] at h
    | succ y =>
      have he := ih y u v (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he.1,he.2⟩

def packet (q : ℕ) (w : Word) :=
  unary (w.length/q) ++ (unary (w.length%q) ++ w)

theorem packet_code (q : ℕ) : SeparatedCode (packet q) := by
  intro x y u v h
  simp only [packet,List.append_assoc] at h
  obtain ⟨he,ht⟩ := unary_code _ _ _ _ h
  obtain ⟨hh,hs⟩ := unary_code _ _ _ _ ht
  have hl : x.length = y.length := by
    calc
      _ = _ := (Nat.div_add_mod x.length q).symm
      _ = _ := by rw [he,hh,Nat.div_add_mod]
  exact List.append_inj hs hl

theorem packet_bound (hq : 1 ≤ q) (x : Word) :
    q*(packet q x).length ≤ (q+1)*x.length + q*(q+1) := by
  simp only [packet,unary,List.length_append,List.length_replicate,List.length_singleton]
  nlinarith only [Nat.mul_div_le x.length q,
    Nat.mul_le_mul_left q (show x.length % q + 1 ≤ q from Nat.mod_lt _ hq)]

def literal (q : ℕ) (l : Literal ℕ) := l.2 :: packet q (encNat l.1)

theorem literal_code (q : ℕ) : SeparatedCode (literal q) := by
  intro x y u v h
  obtain ⟨h₁,h₂⟩ := List.cons.inj h
  obtain ⟨he,ht⟩ := packet_code q _ _ _ _ h₂
  exact ⟨Prod.ext (encNat.injective he) h₁,ht⟩

def seq {α : Type*} (g : α → Word) : List α → Word
  | [] => [false]
  | a::l => true :: (g a ++ seq g l)

theorem seq_code {α : Type*} {g : α → Word} (h : SeparatedCode g) :
    SeparatedCode (seq g) := by
  intro x
  induction x with
  | nil =>
    intro y u v h
    cases y with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons => simp [seq] at h
  | cons a x ih =>
    intro y u v he
    cases y with
    | nil => simp [seq] at he
    | cons b y =>
      rw [seq,seq,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc] at he
      obtain ⟨rfl,ht⟩ := h _ _ _ _ (List.cons.inj he).2
      obtain ⟨rfl,hv⟩ := ih _ _ _ ht
      exact ⟨rfl,hv⟩

def clauseCode (q : ℕ) := seq (literal q)

def cnfCode (q : ℕ) := seq (clauseCode q)

theorem cnf_code (q : ℕ) : SeparatedCode (cnfCode q) :=
  seq_code (seq_code (literal_code q))

def fixed (n : ℕ) (w : Word) := unary (n-w.length) ++ w

theorem fixed_length (hw : w.length ≤ n) : (fixed n w).length = n+1 := by
  simp [fixed,unary]
  omega

theorem fixed_inj (n : ℕ) : Function.Injective (fixed n) :=
  fun _ _ h => (unary_code _ _ _ _ h).2


end Summary

end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
