module

public import QGCT.Spans.Translate

/-!
# Charging a direction that differs locally from a projection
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

def gain (r : Row n) (C : Code n) (g : BooleanFunction n) :=
  r.value (base (extend C g)) - r.value (base C)

theorem base_mono (h : C.words ⊆ D.words) : base C ⊆ base D :=
  Set.union_subset_union Set.Subset.rfl h

theorem gain_pos (r : Row n) (C : Code n) (g : BooleanFunction n) : 0 ≤ gain r C g :=
  sub_nonneg.mpr (r.mono (base_mono (retain C g)))

theorem gain_bound (r : Row n) (C : Code n) (g : BooleanFunction n) :
    gain r C g ≤ r.charge (base C) g + added r (insert g (base C)) g C := by
  have h : base (extend C g) ⊆ extras (insert g (base C)) g C.words := by
    rintro f (hf|hf|hf)
    · exact Or.inl (Set.mem_insert_of_mem _ (in_base C hf))
    · exact Or.inl (Set.mem_insert_of_mem _ (incl C hf))
    exact Or.inr hf
  unfold gain Row.charge added
  linarith only [r.mono h]

theorem gain_chain (r : Row n) (C : Code n) (f g : BooleanFunction n) :
    gain r C (plus f g) ≤ gain r C f + gain r (extend C f) g := by
  let D := extend (extend C f) g
  have hh : plus f g ∈ D.words := D.closed (retain _ g (adjoin C f)) (adjoin _ g)
  have hu := r.mono (base_mono (inside ((retain C f).trans (retain _ g)) hh))
  unfold gain
  linarith only [hu]

def compensated (r : Row n) (C : Code n) (g : BooleanFunction n) (u : C.words) :=
  r.charge (insert (plus g u.val) (base C)) g

theorem compensated_budget (p : Model n I) (C : Code n) (g : BooleanFunction n)
    (u : C.words) : ∑ i, compensated (p.row i) C g u ≤ 4 := by
  let S := insert (plus g u.val) (base C)
  have ht : base C ⊆ S := Set.subset_insert _ _
  have hh := (p.fee univ).pair ((in_base C).trans ht)
    (show plus g u.val ∈ S from Set.mem_insert _ _) (ht (incl C u.property))
  rw [cancel] at hh
  rw [show (∑ i, compensated (p.row i) C g u) = p.total univ S g from rfl,
    Model.total_eq]
  linarith

def Valid (C : Code n) (R : Finset (BitString n)) (g : BooleanFunction n) :=
  ∃ a ∈ C.words, ∃ f ∈ base C, Match R (plus g a) f

theorem trace_count (C : Code n) (R : Finset (BitString n))
    (a : BooleanFunction n) (ha : a ∈ C.words) :
    1 ≤ (count C R:ℝ) * (draw C).prob (fun u => Match R u.val a) := by
  let key (u : C.words) : ↥(catalog C R) := ⟨_,realized.mpr (fits_mem R u.property)⟩
  have h := trace_bound C R a ha key (fun _ _ he => (snap_eq _ _ _).mp (congrArg Subtype.val he))
  simpa only [Fintype.card_coe,count] using h

theorem refund (r : Row n) (hk : count C r.points ≤ 2^k) (h : Valid C r.points g) :
    r.charge (base C) g ≤ 2^k * (draw C).mean (compensated r C g) := by
  obtain ⟨a,ha,f,hf,he⟩ := h
  let P (u : C.words) := Match r.points u.val a
  have hh (u : C.words) (hu : P u) :
      r.charge (base C) g ≤ compensated r C g u := by
    have hn : ∀ x ∈ r.points, plus g u.val x = f x :=
      fun x hx => by rw [← he x hx]; simp only [plus,hu x hx]
    unfold compensated Row.charge
    rw [Set.insert_comm g,insert_free r _ f (Set.mem_insert_of_mem g hf) hn,
      insert_free r _ f hf hn]
  have hp : 1 ≤ (2:ℝ)^k * (draw C).prob P :=
    (trace_count C r.points a ha).trans
      (mul_le_mul_of_nonneg_right (show (count C r.points:ℝ) ≤ (2:ℝ)^k by exact_mod_cast hk)
        ((draw C).pr_nonneg P))
  have hb := (draw C).lower (f := compensated r C g)
    (fun _ => r.nonneg _ _) hh
  refine (le_mul_of_one_le_right (r.nonneg _ _) hp).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end QGCT.Spans
