module

public import QGCT.Spans.Drift
public import QGCT.Spans.Linear

/-!
# A linear space maximizing the shared score at any one scale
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

theorem injective_words (n : ℕ) : Function.Injective (Code.words (n := n)) := by
  rintro ⟨u,_,_⟩ ⟨v,_,_⟩ (h : u = v)
  cases h
  rfl

theorem maximize (A : Code n → Prop) (h : ∃ C, A C) (V : Code n → ℝ) :
    ∃ C : Code n, A C ∧ ∀ D, A D → V D ≤ V C := by
  let : Finite (Code n) := Finite.of_injective _ (injective_words n)
  let S : Set (Code n) := {C | A C}
  exact Set.exists_max_image S V (Set.toFinite _) h

def Linear (C : Code n) := C.words ⊆ (linear n).words

theorem candidate_linear (y : Trial n) : candidate y ∈ (linear n).words :=
  ⟨_,rfl⟩

theorem advance (h : Linear C) (y : Trial n) : Linear (extend C (candidate y)) :=
  inside h (candidate_linear y)

def Eligible (m : ℕ) (r : Row n) :=
  ∀ C : Code n, Linear C → Room m r C ∧
    (load C r.points = 0 → r.value Set.univ ≤ r.value (base C))

def aggregate (p : Model n I) (k d : ℕ) (C : Code n) :=
  ∑ i, score k d (p.row i) C

def optimal (p : Model n I) (k d : ℕ) (C : Code n) :=
  Linear C ∧ ∀ D, Linear D → aggregate p k d D ≤ aggregate p k d C

theorem attains (p : Model n I) (k d : ℕ) : ∃ C, optimal p k d C :=
  maximize Linear ⟨linear n,Set.Subset.rfl⟩ (aggregate p k d)

theorem retreat (p : Model n I) (h : ∀ i, Eligible m (p.row i)) (hk : 0 < k)
    (hc : optimal p k (d+1) C) :
    aggregate p k (d+1) C ≤ aggregate p k d C + 1280*(k:ℝ)*2^m := by
  have hr (y : Trial n) (i : I) : Room m (p.row i) (extend C (candidate y)) :=
    (h i _ (advance hc.1 y)).1
  have hh := sum_le_sum (s := univ) fun i _ =>
    step_credit (p.row i) (fun y => hr y i) hk d
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_div,sum_sub_distrib,
    ← Law.sum (test n (d+1)) univ
      (fun i y => score k (d+1) (p.row i) (extend C (candidate y)))] at hh
  have hs := hh.trans (add_le_add ((test n (d+1)).le_const
    (fun y => hc.2 (extend C (candidate y)) (advance hc.1 y))) (audit_bound p hr (d+1)))
  have hv : (aggregate p k (d+1) C - aggregate p k d C)/(64*k) ≤ 20*2^m :=
    (add_le_add_iff_left (aggregate p k (d+1) C)).mp hs
  rw [div_le_iff₀ (by positivity)] at hv
  linarith

end QGCT.Spans
