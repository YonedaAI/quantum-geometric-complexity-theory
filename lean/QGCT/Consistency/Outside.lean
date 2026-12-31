module

public import QGCT.Consistency.Honesty

/-!
# One obstruction shared by an entire menu of programs

Select the suffix before the program, the row, or the extension
of its answers to shorter inputs. The same suffix works for every
candidate. The selected rows and failing local checks may differ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

variable {I : Type*} [Fintype I] {L : I → Set Word}
  {E : Finset Word} {f : Word → Bool}

def covered (L : I → Set Word) (d p q : ℕ) :=
  univ.biUnion (fun i => honest (L i) d p q)

def spoil (E : Finset Word) (d p q : ℕ) :=
  touched E 3 (raw d) (4*d+2) (Parity.length d p q) (@suffix d p q)

def outside (L : I → Set Word) (E : Finset Word) (d p q : ℕ) :=
  univ \ (covered L d p q ∪ spoil E d p q)

theorem covered_le (hs : ∀ i, Sparse (L i) d p q h) :
    (covered L d p q).card ≤ Fintype.card I*(2^h-1) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  have hi : (honest (L i) d p q).card < 2^h := hs i
  omega

theorem outside_many (hs : ∀ i, Sparse (L i) d p q h) (E : Finset Word) :
    2^d ≤ Fintype.card I*(2^h-1) + E.card + (outside L E d p q).card := by
  have ht : (spoil E d p q).card ≤ E.card := (separated d p q).touched_le E _ _ _ _
  have hc := (card_union_le _ _).trans (Nat.add_le_add (covered_le hs) ht)
  rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,BitString.card]
  omega

theorem outside_avoid (hv : v ∈ outside L E d p q) (hx : Tagged p q v x) : x ∉ E :=
  fun he => (mem_sdiff.mp hv).2 (mem_union.mpr
    (Or.inr (mem_filter.mpr ⟨mem_univ _,x,he,hx⟩)))

theorem outside_wrong (hv : v ∈ outside L E d p q) (i : I) :
    ∃ u : BitString d, ¬ Right (L i) (Parity.word p q u v) := by
  by_contra! he
  exact (mem_sdiff.mp hv).2 (mem_union.mpr (Or.inl
    (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)))

def Matches (L : I → Set Word) (E : Finset Word) (p q : ℕ) (v : BitString d) (G : Set Word) :=
  ∃ i, ∀ u, Parity.word p q u v ∉ E →
    (Parity.word p q u v ∈ G ↔ Parity.word p q u v ∈ L i)

omit [Fintype I] in
theorem Matches.calibrated (hm : Matches L E p q v G) (hd : 0 < d) :
    Matches L E p q v (calibrate G) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,fun u hn => by simpa [calibrate,nonthin u v hd] using hi u hn⟩

theorem Matches.wrong (hm : Matches L E p q v G) (hv : v ∈ outside L E d p q) :
    ∃ u : BitString d, ¬ Right G (Parity.word p q u v) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨u,hu⟩ := outside_wrong hv i
  have hh := hi u (outside_avoid hv (root u v rfl))
  exact ⟨u,fun hr => hu (hh.symm.trans hr)⟩

theorem Matches.triggers (hm : Matches L E p q v G) (hv : v ∈ outside L E d p q) :
    v ∈ signals G E d p q := by
  obtain ⟨u,hu⟩ := hm.wrong hv
  obtain ⟨x,y,z,hf,_⟩ := (root u v rfl).propagate (units p q v) hu
  exact mem_filter.mpr ⟨mem_univ _,x,y,z,hf,outside_avoid hv hf.first,
    outside_avoid hv hf.second,outside_avoid hv hf.third⟩


end Panel

end QGCT.Consistency
