module

public import QGCT.Masking.QueryLeadingAllocation

/-!
# Lower cutoffs with leading coefficient one

Every assignment to at most the classical lower cutoff many entries
is realized by a small circuit. Every table with support of size at
most the coherent lower cutoff is itself realized by a small circuit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Interpolation (Dense Fits)

variable {D P p r s q u h A : ℕ}

def Patterns (n s q : ℕ) :=
  ∀ S : Finset (BitString n), #S ≤ q → ∀ f : BooleanFunction n,
    ∃ g : BooleanFunction n, Fits S f g ∧ size g ≤ s

def Sparse (n s q : ℕ) :=
  ∀ S : Finset (BitString n), #S ≤ q → size (Entropy.table S) ≤ s

theorem Sparse.faces {n : ℕ} (h : Sparse n s q) :
    Faces (fun f => f ∈ Table.circuits n s) q := by
  intro S hS
  refine ⟨fun _ => false,fun f hf => (Table.in_circuits f).mpr ?_⟩
  let T := S.filter fun x => f x
  have he : Entropy.table T = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [Entropy.table,T,hx]
    simp [Entropy.table,T,hx,hf x hx]
  rw [← he]
  exact h T ((card_filter_le ..).trans hS)

theorem Sparse.mono {n q' : ℕ} (h : Sparse n s q) (hq : q' ≤ q) :
    Sparse n s q' := fun S hS => h S (hS.trans hq)

theorem patterns (hP : 0 < P) (b : Band D p r s)
    (hi : Interpolates (precision P) p (quota P p s 1))
    (hr : 2*(p+15) ≤ 2^r) (hv : precision P*24*(p+r) ≤ s) :
    Patterns (p+r) s (quota P p s 1) := by
  intro S hS f
  obtain ⟨g,hg,hg'⟩ := hi _ (classical_capacity hP b hr) S hS f
  exact ⟨g,hg,classical_allocation b.pos hP hv hg'⟩

theorem indicators {l : ℕ} (hP : 0 < P) (b : Band D p r s)
    (hi : Interpolates (precision P) p (quota P p s r)) (hA : Dense A)
    (hw : quota P p s r ≤ 2^(p+l)) (hl : l ≤ h) (hp : h ≤ p) (hr : h ≤ r)
    (ha : precision P*64*(h+1)*A*2^l ≤ p)
    (ho : overhead (p+r) (precision P) l ≤ 2^h) :
    Sparse (p+r) s (quota P p s r) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [← Nat.add_assoc] at ho ⊢
  intro S hS
  exact sparse_allocation b.pos hP b.rpos b.lower (Nat.le_add_left ..)
    (sparse hA hi hw hl hp b.pos ha ho S hS)

theorem lower (hD : 0 < D) (hP : 0 < P) :
    ∀ᶠ p in atTop, ∀ r s, Band D p r s →
      Patterns (p+r) s (quota P p s 1) ∧ Sparse (p+r) s (quota P p s r) := by
  obtain ⟨A,hA⟩ := Interpolation.dense
  filter_upwards [spare D A (precision P) (D+2),interpolation D hP (precision_pos P),
    band_room hD (precision P)] with p hh hi he
  intro r s b
  obtain ⟨h,hl,hp,hr,ha,ho⟩ := hh r s b
  obtain ⟨_,hv,ht⟩ := he r s b
  have h₁ := hi _ _ b 1 (by decide) (Nat.mul_pos hD b.pos)
  have h₂ := hi _ _ b r b.rpos b.right
  have hw := (quota_limit (p := p) (s := s) hP b.rpos).trans
    ((limit_bound hP b).trans (capacity b))
  exact ⟨patterns hP b h₁ ht hv,indicators hP b h₂ hA hw hl hp hr ha ho⟩

end Coherent.Leading

end QGCT.Masking
