module

public import QGCT.Gap.IsolationExcess

/-!
# Exact counting for an ordinary restriction

Pay for every gate that becomes constant or receives
a constant argument. Each live argument entering an
inactive gate contributes an extra deletion. Here
coldness means preserving the value on the slice.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {ρ : Slice n r}

def deleted (ρ : Slice n r) (P : Scheme D) :=
  P.gates.filter (fun z => ρ.Cold z ∨ ∃ x ∈ P.args z, ρ.Cold x)

def crosses (ρ : Slice n r) (P : Scheme D) (z : Wire n) :=
  if ρ.Cold z then (liveSet ρ P ∩ P.args z).card else 0

def crossings (ρ : Slice n r) (P : Scheme D) := ∑ z ∈ P.gates, crosses ρ P z

theorem intersect_card (P : Scheme D) (A : Wire n → Prop) [DecidablePred A]
    (hz : z ∈ P.gates) (hn : x ≠ y) (h : P.args z = {x,y}) :
    (P.all.filter A ∩ P.args z).card =
      (if A x then 1 else 0) + if A y then 1 else 0 := by
  have he : P.all.filter A ∩ P.args z = (P.args z).filter A := by
    ext w
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.source hz h.1,h.2⟩,h.1⟩⟩
  rw [he,h,card_filter,sum_insert (by simp [hn]),sum_singleton]

theorem charge_eq (ρ : Slice n r) (hz : z ∈ P.gates) :
    (coldSet ρ P ∩ P.args z).card + crosses ρ P z =
      (if ρ.Cold z then 1 else 0) + if ρ.Cold z ∨ (∃ x ∈ P.args z, ρ.Cold x) then 1 else 0 := by
  obtain ⟨x,y,hn,h,hd⟩ := P.valid _ hz
  have hc (hx : ρ.Cold x) (hy : ρ.Cold y) : ρ.Cold z := by
    intro a ha
    exact by_contra fun he => (hd.dep _ _ he).elim
      (fun h => h (hx _ ha)) (fun h => h (hy _ ha))
  rw [crosses,liveSet,coldSet,intersect_card P _ hz hn h,intersect_card P _ hz hn h,h]
  by_cases hx : ρ.Cold x <;> by_cases hy : ρ.Cold y <;> by_cases hh : ρ.Cold z <;>
    simp [Slice.Live,hx,hy,hh]
  exact (hh (hc hx hy)).elim

theorem total_charge (ρ : Slice n r) (P : Scheme D) :
    (∑ x ∈ coldSet ρ P, P.degree x) + crossings ρ P =
      (P.gates.filter ρ.Cold).card + (deleted ρ P).card := by
  rw [Net.sum_degrees,crossings,deleted,card_filter,card_filter,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun _ hz => charge_eq ρ hz)

theorem no_cross (ht : P.Trimmed f) (hf : ρ.Cold f) (h : crossings ρ P = 0) :
    deleted ρ P = P.gates := by
  apply filter_eq_self.mpr
  intro z hz
  left
  by_contra hn
  let T := P.gates.filter ρ.Live
  obtain ⟨w,hw,hm⟩ := T.exists_max_image P.rank ⟨z,mem_filter.mpr ⟨hz,hn⟩⟩
  obtain ⟨hw,hv⟩ := mem_filter.mp hw
  obtain ⟨u,hu,he⟩ := ht.used w hw (fun he => hv (he.symm ▸ hf))
  have hc : ρ.Cold u := by_contra fun hh =>
    (P.lower hu he).not_ge (hm u (mem_filter.mpr ⟨hu,hh⟩))
  have hp : 0 < crosses ρ P u := by
    rw [crosses,ite_eq_left hc]
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨mem_filter.mpr ⟨P.node hw,hv⟩,he⟩⟩
  have hh : crosses ρ P u ≤ crossings ρ P := single_le_sum (f:=crosses ρ P)
    (fun _ _ => Nat.zero_le _) hu
  omega

theorem all_cross (ht : P.Trimmed f) (hf : Shows e R f)
    (h : ∀ x ∈ letters e, ρ.Cold x) :
    6 + (∑ x ∈ coldSet ρ P, P.excess x) + crossings ρ P ≤ (deleted ρ P).card := by
  let V := letters e ∪ P.gates.filter ρ.Cold
  have hv : V ⊆ coldSet ρ P := by
    intro x hx
    rcases mem_union.mp hx with ha|hg
    · exact mem_filter.mpr ⟨P.inp (letter_base e ha),h x ha⟩
    exact mem_filter.mpr ((mem_filter.mp hg).imp_left (fun hz => P.node hz))
  have hw : V ⊆ letters e ∪ P.gates :=
    union_subset_union Finset.Subset.rfl (filter_subset _ _)
  have hd : Disjoint (letters e) (P.gates.filter ρ.Cold) :=
    disjoint_left.mpr (fun _ hx hg => P.fresh _ (mem_filter.mp hg).1 (letter_base e hx))
  have hh := degree_budget P f _ _ hv (fun _ hx => letter_user ht hf (hw hx))
  have he : V.card = 7 + (P.gates.filter ρ.Cold).card :=
    (card_union_of_disjoint hd).trans (by rw [letter_count])
  have hc := total_charge ρ P
  omega


def outsideSlice (e : Vertex ⊕ Fin r ≃ Fin n) : Slice n r where
  map := install e (ground 7)
  dark _ := True
  zero := trivial
  free j := e (.inr j)
  inputs := by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact Or.inl ⟨false,by simp [ground]⟩
    | inr j => exact Or.inr ⟨j,rfl,by simp⟩

theorem first_cold (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    (hz : ∀ x, Frozen e R (ground 7) x → ρ.Cold x) :
    3 ≤ ∑ x ∈ coldSet ρ P, P.excess x := by
  have he := B.many ht hf
  rw [← B.size ht hf] at he
  have hs : B.fixed ⊆ coldSet ρ P :=
    fun _ hx => mem_filter.mpr ⟨(Net.mem_forks.mp (B.forks ht hx)).1,hz _ (B.zero ht hf _ hx)⟩
  apply he.trans
  apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
  simpa using sum_le_sum (s:=B.fixed) (fun _ hx => Net.fork_excess (B.forks ht hx))

abbrev Independent (e : Vertex ⊕ Fin r ≃ Fin n) (f : Wire n) := Shows e (fun _ => True) f

theorem eliminate (ht : P.Trimmed f) (hf : Independent e f) :
    10 ≤ (deleted (outsideSlice e) P).card := by
  have hd : (outsideSlice e).Cold f := fun a _ =>
    (hf.eq a trivial _).trans (hf.eq _ trivial _).symm
  by_cases h : crossings (outsideSlice e) P = 0
  · rw [no_cross ht hd h]
    exact shown_ten ht hf
  obtain ⟨B⟩ := first_exists hf ht
  have hh := first_cold (ρ:=outsideSlice e) B ht hf (fun _ he => he)
  have hx : ∀ x ∈ letters e, (outsideSlice e).Cold x := by
    intro x hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    intro s _
    change install e (ground 7) s (e (.inl i)) = install e (ground 7) (ground r) (e (.inl i))
    rw [install_left,install_left]
  have hu := all_cross ht hf hx
  omega

end QGCT.Gap.PairTests.Isolation
