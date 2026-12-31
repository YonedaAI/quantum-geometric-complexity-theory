module

public import QGCT.Catalog.SATRows

/-!
# A pressure bound for every choice of the row candidate

For a single machine the number of rows it can handle is limited
by its product budget and positive-error quota. For all machines,
the number of different responses is limited by the width left
after the forced reading time.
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

namespace Rows

open Paired

variable {t u : ℕ} {L : Set (List Bool)}

def held (L : Set (List Bool)) (d p t : ℕ) : Finset (Name d) :=
  univ.filter (Handles L p t)

theorem held_card (H : Cheap L (span d p) b) (hb : b < 8*(h*(h-1))) :
    (held L d p t).card < 2^(h+t) := by
  let A := held L d p t
  let family : Unit → Set (List Bool) := fun _ => L
  let r := @Errors.Clash d Unit family p b
  let w := fun _ : Name d => (1:ℕ)
  have hd (i : Name d) (hi : i ∈ A) : Errors.degree r w A i ≤ 2^t := by
    have hs : A.filter (r i) ⊆ misses L p i := by
      intro j hj
      obtain ⟨_,_,_,_,_,he,_⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,he⟩
    have hu := (card_le_card hs).trans (mem_filter.mp hi).2.2
    simpa [Errors.degree,Errors.mass,w] using hu
  have he : Errors.energy r w A ≤ A.card*2^t := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun i hi => by simpa [w] using hd i hi)
  have hr : Errors.Reached family p b A := fun i hi => ⟨(),H,(mem_filter.mp hi).2.1⟩
  have hu : A.card^2 ≤ (2^h-1) * Errors.energy r w A := by
    simpa [Errors.mass,w,r] using Errors.pressure family w hr hb
  have hk : A.card * A.card ≤ A.card * ((2^h-1)*2^t) := by
    rw [← pow_two]
    exact hu.trans ((Nat.mul_le_mul_left _ he).trans_eq (by ring))
  rw [pow_add]
  rcases A.eq_empty_or_nonempty with hz|hz
  · change A.card < _
    simp [hz]
  exact (Nat.le_of_mul_le_mul_left hk (card_pos.mpr hz)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos h; omega) (Nat.two_pow_pos _))

def Represents (M : MultiTapeTM k Bool Q) (p t : ℕ) (A : Finset (Name d)) :=
  ∀ i, i ∈ A ↔ M.Computes (sample p i i) [false] ∧
    (univ.filter (fun j => M.Computes (sample p i j) [false])).card ≤ 2^t

def Useful (p t b : ℕ) (A : Finset (Name d)) :=
  A.Nonempty ∧ ∃ L, Cheap L (span d p) b ∧ A = held L d p t

def allRows (d p t b : ℕ) :=
  (univ.filter (fun A : Finset (Name d) => Useful p t b A)).biUnion id

theorem same {k' q q' : ℕ} {P : MultiTapeTM k Bool (Fin q)} {Z : MultiTapeTM k' Bool (Fin q')}
    {A B : Finset (Name d)} {hP : Census.FitsWidth k q u} {hZ : Census.FitsWidth k' q' u}
    (hp : Represents P p t A) (hz : Represents Z p t B)
    (he : Census.stamp hP P = Census.stamp hZ Z) : A = B := by
  ext i
  simp only [hp i,hz i,Census.stamp_eq he]

theorem Useful.represent {A : Finset (Name d)} (H : Useful p t b A) (ht : t < d)
    (hb : b < read d p t * (u+1)) :
    ∃ (k q : ℕ) (P : MultiTapeTM k Bool (Fin q)), Census.FitsWidth k q u ∧
      Represents P p t A := by
  obtain ⟨hn,L,⟨k,Q,hQ,M,T,S,hM,hc⟩,rfl⟩ := H
  obtain ⟨i,hi⟩ := hn
  have hr := time hM (mem_filter.mp hi).2 ht
  have hu : costBits k Q T S ≤ u := by
    by_contra! hx
    exact hb.not_ge ((Nat.mul_le_mul hr hx).trans ((Nat.mul_comm _ _).le.trans hc))
  let _ := Fintype.ofFinite Q
  let e : Q ↪ Fin (Nat.card Q) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin,Nat.card_eq_fintype_card]))
  let P := M.map e (Function.Embedding.refl Bool)
  have hs (j l : Name d) : P.Computes (sample p j l) [false] ↔ sample p j l ∉ L := by
    have hx := Census.rename e (hM _ (sample_length p j l)).1
    refine ⟨fun hh hl => ?_,fun h => by simpa [P,MultiTapeTM.indicator,h] using hx⟩
    have he := hx.unique hh
    simp [MultiTapeTM.indicator,hl] at he
  refine ⟨k,_,P,Census.of_run (hM _ (sample_length p i i)) hu,fun j => ?_⟩
  simp [held,Handles,misses,hs]

end Rows

end QGCT.Catalog.Split
