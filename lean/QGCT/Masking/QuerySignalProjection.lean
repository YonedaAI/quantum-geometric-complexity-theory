module

public import QGCT.Masking.QuerySignalTemplates

/-!
# A universal face inside the depth-one obstruction
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

open Cslib.Circuits

variable (J : Template n j)

structure Assembled (m l : ℕ) (J : Template n j) : Prop where
  local_axes : LocalDerivative m J.base
  reference : size J.base ≤ 6*(n+1)^2
  control : size J.mask ≤ 2*n+1
  pairs : ∀ u, EvenAgreement (J.write u) J.base 1
  edits : ∀ u v, Noise.edits (J.write u) (J.write v) ≤ 2^(2*j+l)

theorem assembled_seed [NeZero j] (hm : 2*j ≤ m) : Assembled m 0 (seed j) := by
  constructor
  · exact local_short (by omega) _
  · have hh := (Noise.oddBit_degree (wordBasis j) 0 (show 1<2^1 by decide)).size
    exact (Nat.le_add_right ..).trans hh
  · have hh : size (seed j).mask ≤ 1 :=
      (Synthesis.const (s:=inputs (1*j+j)) true).complexity_le
    omega
  · intro u
    rw [seed_write]
    exact odd_even_moment (wordBasis j) 0 u
  intro u v
  exact (Noise.edits_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Assembled.extend {J : Template n j} (h : Assembled m l J) (hp : p+1≤m) :
    Assembled m (l+1) (J.extend p) := by
  constructor
  · change LocalDerivative m (branch J.base J.base p)
    rw [branch_same]
    exact h.local_axes.split (local_short hp _)
  · change size (branch J.base J.base p) ≤ _
    rw [branch_same]
    apply (split_size ..).trans
    have hu : 6*(n+1)^2 + (2*(p+1)+1)+4 ≤ 6*(n+(p+1)+1)^2 := by
      nlinarith only [Nat.zero_le p,Nat.zero_le n,Nat.zero_le (n*p),Nat.zero_le (p^2)]
    exact (Nat.add_le_add_right (Nat.add_le_add h.reference (trigger_size p)) _).trans hu
  · apply (Boolean.complexity_and_le (J.mask ∘ front n (p+1))
      (detector p ∘ back n (p+1))).trans
    apply (Nat.add_le_add_right (Nat.add_le_add
      ((complexity_pad (p+1) J.mask).trans h.control)
      ((complexity_select (detector p) (Fin.natAdd n)).trans (detector_size p))) 1).trans
    omega
  · intro u
    rw [Template.extend_write]
    exact branch_pair (h.pairs u) p
  intro u v
  rw [Template.extend_write,Template.extend_write,branch_edits,← Nat.add_assoc,pow_succ']
  exact Nat.mul_le_mul_left _ (h.edits u v)

theorem assembled [NeZero j] (hm : 2*j ≤ m) (hn : 2*j ≤ n)
    (ht : n ≤ 2*j+l*m) : ∃ J : Template n j, Assembled m l J := by
  induction l generalizing n with
  | zero =>
    rw [Nat.zero_mul,add_zero] at ht
    rw [show n=1*j+j by omega]
    exact ⟨_,assembled_seed hm⟩
  | succ l ih =>
    by_cases hx : n ≤ 2*j+l*m
    · obtain ⟨J,h⟩ := ih hn hx
      exact ⟨J,h.local_axes,h.reference,h.control,h.pairs,fun u v =>
        (h.edits u v).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    rw [Nat.succ_mul l m] at ht
    obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge hx)
    rw [hp,Nat.add_assoc _ p 1]
    obtain ⟨J,h⟩ := ih (Nat.le_add_right ..) le_rfl
    exact ⟨_,h.extend (p:=p) (by omega)⟩

structure Universal (m l : ℕ) (J : Template n j) : Prop where
  promise : Tree m 1 J.base
  reference : size J.base ≤ 6*(n+1)^2
  control : size J.mask ≤ 2*n+1
  short : ∀ u v, Truncated 1 (J.write u) (J.write v)
  edits : ∀ u v, Noise.edits (J.write u) (J.write v) ≤ 2^(2*j+l+1)

theorem universal [NeZero j] (hm : 2*j ≤ m) (hn : m ≤ n)
    (ht : n ≤ 2*j+l*m) : ∃ J : Template (n+1) j, Universal m l J := by
  obtain ⟨J,h⟩ := assembled hm (hm.trans hn) ht
  refine ⟨J.balanced,h.local_axes.balance.tree (by omega),?_,?_,?_,?_⟩
  · apply (Magnitude.balanced_size _).trans
    apply (Nat.add_le_add_right h.reference _).trans
    nlinarith only [Nat.zero_le n]
  · apply (complexity_select J.mask Fin.succ).trans
    exact h.control.trans (by omega)
  · intro u v
    rw [Template.balanced_write,Template.balanced_write]
    exact (truncated_balance (r:=1) (h.pairs u)).to_pair (truncated_balance (h.pairs v))
  intro u v
  rw [Template.balanced_write,Template.balanced_write,balance_edits,pow_succ']
  exact Nat.mul_le_mul_left _ (h.edits u v)

end Coherent.Quotients.Fusion

end QGCT.Masking
