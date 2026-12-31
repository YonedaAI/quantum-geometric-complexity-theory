module

public import QGCT.Masking.QueryPairsDetectable
public import QGCT.Masking.Padding

/-!
# A common obstruction to detecting every visible table

A low-dimensional address restriction can prescribe a full derivative
table on a half cube. When this outnumbers the forbidden derivatives,
there is a visible candidate. All tests of sufficiently low degree
still vanish on the entire restriction, by the face criterion.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open Noise (push)
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram

variable {m n t q s : ℕ} {F : Finset (BooleanFunction (m+1+t))}

def switch (m t : ℕ) := Fin.append (push true (origin m)) (origin t)

theorem pair_pad (f : BooleanFunction (m+1)) (t : ℕ) :
    pairTable (pad t f) (origin _) (switch m t) =
      pad t (pairTable f (origin _) (push true (origin m))) := by
  funext y
  have he : front (m+1) t (shift (switch m t) y) =
      shift (push true (origin m)) (front (m+1) t y) := by
    change shift (front (m+1) t (switch m t)) _ = _
    rw [switch,front_append]
    rfl
  simp only [pairTable,pad,translates,Function.comp_apply,shift_origin,he]

theorem switch_inj (m t : ℕ) : Function.Injective
    (fun f : BooleanFunction m => pairTable (pad t (half f)) (origin _) (switch m t)) := by
  intro f g h
  simp only [pair_pad] at h
  have he := congrArg (side false) (pad_injective _ _ h)
  rw [← cross_is_pair,← cross_is_pair] at he
  funext y
  simpa [cross,side,half] using congrFun he y

theorem visible_small (h : #(family F) < 2^(2^m)) :
    ∃ f : BooleanFunction (m+1), Visible F (pad t f) := by
  by_contra! he
  let φ (f : BooleanFunction m) := pairTable (pad t (half f)) (origin _) (switch m t)
  have hh (f) : φ f ∈ family F := by
    by_contra hf
    exact he _ ⟨_,_,hf⟩
  have hc : #(univ : Finset (BooleanFunction m)) ≤ #(family F) :=
    card_le_card_of_injOn φ (fun f _ => hh f) (switch_inj m t).injOn
  exact h.not_ge (by simpa [BooleanFunction,BitString] using hc)

theorem pad_blocked (h : Faces (fun f => f ∈ Table.circuits m s) q)
    (t : ℕ) (x : BooleanFunction m) :
    ¬ Possible (cloud (Table.circuits (m+t) s)) (pad t x) q := by
  intro hh
  obtain ⟨p,hp,hx,hf⟩ := hh.polynomial
  have hu : Possible (Table.circuits m s) x q := by
    refine polynomial_possible (pull_expansion hp (front m t)) ⟨hx,fun g hg => hf _ (own_cloud ?_)⟩
    exact (Table.in_circuits _).mpr ((complexity_pad t g).trans ((Table.in_circuits _).mp hg))
  obtain ⟨E,he,hE⟩ := hu
  have hl := E.face_bound h (ε := 0) le_rfl (fun f hh => (hE f hh).le) x
  exact he.not_ge (by simpa using hl)

theorem late (hf : #(family (Table.circuits (m+1+t) s)) < 2^(2^m))
    (h : Faces (fun f => f ∈ Table.circuits (m+1) s) (2*q)) :
    ∃ x, Visible (Table.circuits (m+1+t) s) x ∧
      ¬ Possible (cloud (Table.circuits (m+1+t) s)) x (2*q) ∧
      ¬ Gains (Table.circuits (m+1+t) s) q x := by
  obtain ⟨f,he⟩ := visible_small hf
  exact ⟨_,he,pad_blocked h t f,fun h' => pad_blocked h t f h'.ordinary⟩

end Coherent.Pairs

end QGCT.Masking
