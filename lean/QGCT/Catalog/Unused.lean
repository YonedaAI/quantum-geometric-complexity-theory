module

public import QGCT.Catalog.Blocks

/-!
# Counting constant pairs in unaffected row blocks

At most three blocks occur in a three-edge walk. In each remaining block
at least 512 rows have a common value. Pairing the first 256 such rows
with the last 256 supplies 65536 different two-row changes.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

variable {l : ℕ}

theorem select {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p]
    (h : k ≤ Fintype.card {x // p x}) : ∃ E : Fin k ↪ X, ∀ i, p (E i) := by
  let e := (Fin.castLEEmb h).trans (Fintype.equivFin {x // p x}).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype p),fun i => (e i).property⟩

theorem common (w : Fin 1024 → Bool) :
    ∃ E : Fin 512 ↪ Fin 1024, ∃ b, ∀ i, w (E i) = b := by
  by_cases h : 512 ≤ Fintype.card {i // w i = true}
  · obtain ⟨E,hE⟩ := select _ h
    exact ⟨E,true,hE⟩
  have hn : 512 ≤ Fintype.card {i // ¬w i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  obtain ⟨E,hE⟩ := select _ hn
  exact ⟨E,false,fun i => Bool.eq_false_iff.mpr (hE i)⟩

theorem block_of (e : Rows m l) (hl : 0 < l) (hd : D ∈ masks e) :
    ∃ t : Fin l, ∀ x ∈ D, (e.symm x).1 = t := by
  obtain ⟨(_|⟨t,i,j⟩),rfl⟩ := hd
  · exact ⟨⟨0,hl⟩,fun _ h => False.elim h⟩
  refine ⟨t,?_⟩
  rintro _ (rfl|h)
  · rw [Equiv.symm_apply_apply]
  rw [Set.mem_singleton_iff.mp h,Equiv.symm_apply_apply]

theorem unused (e : Rows m l) (hl : 0 < l) {F : Set (BitString m)}
    (hu : D ∈ masks e) (hv : E ∈ masks e) (hw : F ∈ masks e) :
    ∃ s : Fin (l-3) ↪ Fin l, ∀ t i, e (s t,i) ∉ D ∪ E ∪ F := by
  obtain ⟨a,ha⟩ := block_of e hl hu
  obtain ⟨b,hb⟩ := block_of e hl hv
  obtain ⟨c,hc⟩ := block_of e hl hw
  let W : Finset (Fin l) := {a,b,c}
  have hh : l-3 ≤ Fintype.card {t // t ∉ W} := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
    exact Nat.sub_le_sub_left Finset.card_le_three _
  obtain ⟨s,hs⟩ := select _ hh
  refine ⟨s,?_⟩
  intro t i hi
  have hx : (e.symm (e (s t,i))).1 ∈ W := by
    rcases hi with (h|h)|h
    · rw [ha _ h];simp [W]
    · rw [hb _ h];simp [W]
    rw [hc _ h];simp [W]
  rw [Equiv.symm_apply_apply] at hx
  exact hs t hx

abbrev PairIndex (l : ℕ) := Fin (l-3) × Fin 256 × Fin 256

def change (e : Rows m l) (s : Fin (l-3) ↪ Fin l) (q : Fin l → Fin 512 ↪ Fin 1024)
    (p : PairIndex l) : Set (BitString m) :=
  let t := s p.1
  {e (t,q t (Fin.castAdd 256 p.2.1)),e (t,q t (Fin.natAdd 256 p.2.2))}

theorem change_injective (e : Rows m l) (s : Fin (l-3) ↪ Fin l)
    (q : Fin l → Fin 512 ↪ Fin 1024) : Function.Injective (change e s q) := by
  rintro ⟨t,i,j⟩ ⟨u,a,b⟩ he
  change {e (s t,q (s t) (Fin.castAdd 256 i)),e (s t,q (s t) (Fin.natAdd 256 j))} =
    ({e (s u,q (s u) (Fin.castAdd 256 a)),e (s u,q (s u) (Fin.natAdd 256 b))} :
      Set (BitString m)) at he
  rcases Set.pair_eq_pair_iff.mp he with ⟨he,he'⟩|⟨he,_⟩
  · have ht := s.injective (Prod.mk.inj (e.injective he)).1
    subst u
    have hi := (q _).injective (Prod.mk.inj (e.injective he)).2
    have hj := (q _).injective (Prod.mk.inj (e.injective he')).2
    exact Prod.ext rfl (Prod.ext (Fin.castAdd_injective _ _ hi) (Fin.natAdd_injective _ _ hj))
  have ht := s.injective (Prod.mk.inj (e.injective he)).1
  subst u
  have hi := (q _).injective (Prod.mk.inj (e.injective he)).2
  have hv : i.val = 256 + b.val := congrArg Fin.val hi
  omega

end Moves

end QGCT.Catalog
