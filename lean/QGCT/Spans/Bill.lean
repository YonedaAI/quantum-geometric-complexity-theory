module

public import QGCT.Spans.Payment

/-!
# Uniform cost of locally valid extensions in every background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def invoice (k : ℕ) (r : Row n) (C : Code n) (g : BooleanFunction n) :=
  2^k * (draw C).mean (compensated r C g) + added r (insert g (base C)) g C

theorem invoice_pos (k : ℕ) (r : Row n) (C : Code n) (g : BooleanFunction n) :
    0 ≤ invoice k r C g :=
  add_nonneg (mul_nonneg (by positivity)
    ((draw C).nonneg fun _ => r.nonneg _ _)) (added_pos _ _ _ _)

theorem invoice_covers (r : Row n) (hk : Room k r C) (h : Valid C r.points g) :
    gain r C g ≤ invoice k r C g :=
  by
    rcases hk with hh|hh
    · exact (gain_bound r C g).trans (add_le_add (refund r hh h) le_rfl)
    exact le_trans (sub_nonpos.mpr ((r.mono (Set.subset_univ _)).trans hh))
      (invoice_pos _ _ _ _)

theorem invoice_total (p : Model n I) (hk : ∀ i, Room k (p.row i) C)
    (g : BooleanFunction n) :
    ∑ i, invoice k (p.row i) C g ≤ 20 * 2^k := by
  simp only [invoice,sum_add_distrib,← mul_sum]
  rw [← Law.sum (draw C) univ (fun i => compensated (p.row i) C g)]
  have hh := (draw C).le_const (compensated_budget p C g)
  have ht : base C ⊆ insert g (base C) := Set.subset_insert _ _
  have hn := translates_cost p hk ((in_base C).trans ht) (Set.mem_insert _ _) ((incl C).trans ht)
  linarith only [hn,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^k)]

theorem gain_of_fit (r : Row n) (h : C.Fits r.points g) : gain r C g = 0 := by
  apply le_antisymm _ (gain_pos r C g)
  refine sub_nonpos.mpr (covers r ?_)
  rintro a (ha|ha|⟨v,hv,rfl⟩)
  · exact ⟨a,in_base C ha,fun _ _ => rfl⟩
  · exact ⟨a,incl C ha,fun _ _ => rfl⟩
  obtain ⟨u,hu,he⟩ := fits_plus h (fits_mem r.points hv)
  exact ⟨u,incl C hu,fun x hx => (he x hx).symm⟩

theorem shift_le (r : Row n) (h : C.Fits r.points (plus f g)) :
    gain r C f ≤ gain r C g := by
  apply sub_le_sub _ le_rfl
  refine covers r ?_
  rintro a (ha|ha|⟨v,hv,rfl⟩)
  · exact ⟨a,in_base _ ha,fun _ _ => rfl⟩
  · exact ⟨a,incl _ (retain _ _ ha),fun _ _ => rfl⟩
  have ht := fits_mono (retain C g) (fits_plus h (fits_mem r.points hv))
  have hu := fits_plus ht (fits_mem r.points (adjoin C g))
  have he : plus (plus (plus f g) v) g = plus f v := by
    funext x
    change (f x ^^ g x ^^ v x ^^ g x) = (f x ^^ v x)
    cases f x <;> cases g x <;> cases v x <;> rfl
  rw [he] at hu
  obtain ⟨u,hu,he⟩ := hu
  exact ⟨u,incl _ hu,fun x hx => (he x hx).symm⟩

theorem shift_eq (r : Row n) (h : C.Fits r.points (plus f g)) :
    gain r C f = gain r C g := by
  exact le_antisymm (shift_le r h) (shift_le r (by
    rw [show plus g f = plus f g by funext x; simp [plus,Bool.xor_comm]]
    exact h))

end QGCT.Spans
