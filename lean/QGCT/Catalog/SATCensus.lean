module

public import QGCT.Catalog.SATWidth
public import QGCT.Catalog.SATScale

/-!
# All sound candidate languages at once

Take the union of all negative diagonal answers available from
a sound candidate below a given product budget. Counting finite
control tables bounds the number of distinct responses, and the
paired crossing argument bounds each response's size.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Census

open Paired

variable {u : ℕ} {L : Set (List Bool)}

def Useful (d p b : ℕ) (R : Finset (Name d)) :=
  R.Nonempty ∧ ∃ L, Cheap L (span d p) b ∧ Positive L (span d p) ∧ R = rejects d p L

def slate (d p b : ℕ) := univ.filter (Useful d p b)
def seen (d p b : ℕ) := (slate d p b).biUnion id

theorem Useful.allowed (H : Useful d p b R) : Allowed p b R := by
  obtain ⟨_,L,h,hL,rfl⟩ := H
  exact of_positive h hL rfl

theorem Useful.witness (H : Useful d p b R) (hd : 0 < d)
    (hb : b < (span d p-19)*(u+1)) :
    ∃ (k q : ℕ) (A : MultiTapeTM k Bool (Fin q)), FitsWidth k q u ∧
      ∀ i, i ∈ R ↔ A.Computes (sample p i i) [false] := by
  obtain ⟨hn,L,⟨k,Q,hQ,M,T,S,hM,hc⟩,hL,rfl⟩ := H
  obtain ⟨i,hi⟩ := hn
  have ht := time hM hL rfl hd (mem_filter.mp hi).2
  have hu : costBits k Q T S ≤ u := by
    by_contra! hx
    exact hb.not_ge ((Nat.mul_le_mul ht hx).trans ((Nat.mul_comm _ _).le.trans hc))
  let _ := Fintype.ofFinite Q
  let e : Q ↪ Fin (Nat.card Q) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin,Nat.card_eq_fintype_card]))
  refine ⟨k,_,M.map e (Function.Embedding.refl Bool),of_run (hM _ (sample_length p i i)) hu,?_⟩
  intro j
  have hs := rename e (hM _ (sample_length p j j)).1
  constructor
  · intro hj
    simpa [MultiTapeTM.indicator,(mem_filter.mp hj).2] using hs
  intro hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro hh
  have he := hs.unique hj
  simp [MultiTapeTM.indicator,hh] at he

theorem slate_card (hd : 0 < d) (hb : b < (span d p-19)*(u+1)) :
    (slate d p b).card ≤ 2^(bits u) := by
  let F := slate d p b
  choose k q A hA hR using fun R : ↥F =>
    Useful.witness (mem_filter.mp R.property).2 hd hb
  let f (R : ↥F) := stamp (hA R) (A R)
  have hi : Function.Injective f := by
    intro R S he
    apply Subtype.ext
    ext i
    rw [hR R,hR S]
    exact stamp_eq he _ _
  simpa only [Fintype.card_coe,indices] using Fintype.card_le_of_injective f hi

theorem seen_iff (i : Name d) :
    i ∈ seen d p b ↔ ∃ L, CanReject L (span d p) b (sample p i i) := by
  constructor
  · intro hi
    obtain ⟨R,hR,hr⟩ := mem_biUnion.mp hi
    obtain ⟨_,L,h,hL,rfl⟩ := (mem_filter.mp hR).2
    exact ⟨L,h,hL,(mem_filter.mp hr).2⟩
  rintro ⟨L,h,hL,hi⟩
  have hh : i ∈ rejects d p L := mem_filter.mpr ⟨mem_univ _,hi⟩
  exact mem_biUnion.mpr ⟨rejects d p L,mem_filter.mpr
    ⟨mem_univ _,⟨_,hh⟩,L,h,hL,rfl⟩,hh⟩

def exponent (u : ℕ) := bits u + (2*(u+1)+1)

theorem seen_card (hd : 0 < d) (hb : b < (span d p-19)*(u+1)) :
    (seen d p b).card < 2^(exponent u) := by
  have hh : b ≤ distance d p * (2*(u+1)) := by
    rw [← Nat.mul_assoc]
    exact hb.le.trans (Nat.mul_le_mul_right _ (by unfold span distance; omega))
  have hu := sizes (slate d p b) (fun _ h => Useful.allowed (mem_filter.mp h).2) hh
  rw [exponent,pow_add]
  refine (hu.trans (Nat.mul_le_mul_right _ (slate_card hd hb))).trans_lt ?_
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  have := Nat.two_pow_pos (2*(u+1)+1)
  omega

end Census

end QGCT.Catalog.Split
