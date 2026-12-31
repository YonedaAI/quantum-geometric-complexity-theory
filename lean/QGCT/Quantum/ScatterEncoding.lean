module

public import QGCT.Quantum.ScatterMatching

/-!
# Set intersection under arbitrary mixing of the two encodings
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter


variable {U : Type} [DecidableEq U] {D M X Y : Finset U} {π : Perm U}

def word (π : Perm U) (X : Finset U) (v : U) := decide (∃ i ∈ X, v = i ∨ v = π i)

def stitch (D : Finset U) (a b : U → Bool) (i : U) := if i ∈ D then a i else b i

namespace Match

variable (h : Match π D M)
include h

omit [DecidableEq U] in
lemma apart {i j : U} (hi : i ∈ M) (hj : j ∈ M) : π i ≠ j := by
  rintro rfl
  rcases h.split with ha|ha
  · exact (ha _ hi).2 (ha _ hj).1
  exact (ha _ hj).1 (ha _ hi).2

omit [DecidableEq U] in
lemma same {i j v : U} (hi : i ∈ M) (hj : j ∈ M)
    (hv : v = i ∨ v = π i) (hp : π v = j ∨ π v = π j) :
    i = j ∧ (v ∈ D ↔ π v ∉ D) := by
  have hs (k) (hk : k ∈ M) : k ∈ D ↔ π k ∉ D := by
    rcases h.split with ha|ha
    · exact iff_of_true (ha _ hk).1 (ha _ hk).2
    exact iff_of_false (ha _ hk).1 (not_not.mpr (ha _ hk).2)
  rcases hv with rfl|rfl
  · exact ⟨π.injective (hp.resolve_left (h.apart hi hj)),hs _ hi⟩
  have he := hp.resolve_right (fun e => h.apart hi hj (π.injective e))
  obtain rfl := h.clean _ hi _ hj he
  rw [he]
  exact ⟨rfl,by simpa using (hs _ hi).not.symm⟩

lemma reads (hx : X ⊆ M) (hy : Y ⊆ M) :
    (∃ i, stitch D (word π X) (word π Y) i = true ∧
      stitch D (word π X) (word π Y) (π i) = true) ↔ ¬Disjoint X Y := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨v,hv,hp⟩
    have get (u) (hu : stitch D (word π X) (word π Y) u = true) :
        ∃ i ∈ M, (u = i ∨ u = π i) ∧ (u ∈ D → i ∈ X) ∧ (u ∉ D → i ∈ Y) := by
      by_cases hd : u ∈ D
      · simp only [stitch,hd,ite_true,word,decide_eq_true_eq] at hu
        obtain ⟨i,hi,he⟩ := hu
        exact ⟨i,hx hi,he,fun _ => hi,fun hn => False.elim (hn hd)⟩
      simp only [stitch,hd,ite_false,word,decide_eq_true_eq] at hu
      obtain ⟨i,hi,he⟩ := hu
      exact ⟨i,hy hi,he,fun h => False.elim (hd h),fun _ => hi⟩
    obtain ⟨i,hi,hvi,hvi',hvi''⟩ := get v hv
    obtain ⟨j,hj,hpj,hpj',hpj''⟩ := get _ hp
    obtain ⟨rfl,he⟩ := h.same hi hj hvi hpj
    by_cases hd : v ∈ D
    · exact ⟨i,hvi' hd,hpj'' (he.mp hd)⟩
    exact ⟨i,hpj' (not_not.mp (mt he.mpr hd)),hvi'' hd⟩
  rintro ⟨i,hi,hj⟩
  refine ⟨i,?_,?_⟩ <;> unfold stitch <;> split <;> apply decide_eq_true
  · exact ⟨i,hi,Or.inl rfl⟩
  · exact ⟨i,hj,Or.inl rfl⟩
  · exact ⟨i,hi,Or.inr rfl⟩
  exact ⟨i,hj,Or.inr rfl⟩

theorem encode :
    ∃ E : Finset (Fin M.card) → U → Bool, ∀ X Y,
      (∃ i, stitch D (E X) (E Y) i = true ∧ stitch D (E X) (E Y) (π i) = true) ↔
        ¬Disjoint X Y := by
  let e : Fin M.card ↪ U := M.equivFin.symm.toEmbedding.trans ⟨_,Subtype.val_injective⟩
  have he (X : Finset (Fin M.card)) : X.map e ⊆ M := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact (M.equivFin.symm i).property
  exact ⟨fun X => word π (X.map e),fun X Y => (h.reads (he X) (he Y)).trans (disjoint_map e).not⟩

end Match

end QGCT.Quantum.Scatter
