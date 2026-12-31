module

public import QGCT.Cycles.SatCloudEmbedded

/-!
# Independent address cuts preserving a fixed assignment

At each of the first a complete address pairs, either leave the pair
as written or terminate the name and give it the sign of the current
address prefix. The first such stop determines the decoded literal.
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

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {τ : ℕ → Bool}

def Short (τ : ℕ → Bool) (a : ℕ) (l : Literal ℕ) :=
  l.1 < 2^a ∧ Literal.eval τ l = true

theorem stop_short (τ : ℕ → Bool) (a : ℕ) (s : Word) :
    Short τ a (lit (false::τ 0::s)) := by
  change 0 < (2:ℕ)^a ∧ Literal.eval τ (0,τ 0) = true
  exact ⟨by positivity,by simp [Literal.eval]⟩

theorem pair_short (b : Bool) (s : Word) (h : Short (τ ∘ Nat.bit b) a (lit s)) :
    Short τ (a+1) (lit (true::b::s)) := by
  have he : lit (true::b::s) = (Nat.bit b (lit s).1,(lit s).2) := by
    simp only [lit,Decoder.pair,Decoder.nat,Decoder.bool,undelimit_true_cons_cons,
      dropDelimited_true_cons_cons,ofBits,List.foldr_cons]
  rw [he]
  refine ⟨?_,h.2⟩
  change Nat.bit b (lit s).1 < 2^(a+1)
  rw [Nat.bit_val,pow_succ]
  have ht := h.1
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem cuts (τ : ℕ → Bool) (s : Word) (h : a ≤ (undelimit s).length) :
    Pattern s a (fun u => u=s ∨ Short τ a (lit u)) := by
  induction a generalizing τ s with
  | zero => exact (fixed _).map (fun _ _ he => Or.inl he)
  | succ a ih =>
    match s with
    | [] | [true] | false::_ => simp [undelimit] at h
    | true::b::s =>
      rw [undelimit_true_cons_cons,List.length_cons] at h
      have hh := ih (τ ∘ Nat.bit b) s (Nat.le_of_succ_le_succ h)
      have hp : Pattern [true,b] 1 (fun z => z=[true,b] ∨ z=[false,τ 0]) :=
        pair rfl (by simp)
      nth_rw 1 [Nat.add_comm a 1]
      refine hp.append hh (fun u v _ _ hu hv => ?_)
      rcases hu with rfl|rfl
      · rcases hv with rfl|he
        · exact Or.inl rfl
        exact Or.inr (pair_short b _ he)
      exact Or.inr (stop_short ..)

theorem cut_clause {w : Word} {l : Literal ℕ}
    (hl : l ∈ clause w) (ha : 2^a ≤ l.1) (τ : ℕ → Bool) :
    Pattern w a (fun y => y=w ∨ ∃ u ∈ clause y, Short τ a u) := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
  have hh : (ofBits (undelimit s)).size ≤ (undelimit s).length := by
    rw [← Nat.size_eq_bits_len,← Encoding.encNat_apply]
    exact length_encNat_ofBits_le _
  have he : a ≤ (undelimit s).length := (Nat.lt_size.mpr ha).le.trans hh
  refine ((cuts τ s he).frame hs).map (fun y _ hy => ?_)
  rcases hy with h|⟨v,hv,hne,hv'⟩
  · exact Or.inl h
  exact Or.inr ⟨_,List.mem_map_of_mem hv,hv'.resolve_left hne⟩


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
