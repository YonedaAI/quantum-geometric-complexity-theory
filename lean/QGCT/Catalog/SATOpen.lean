module

public import QGCT.Catalog.SATCompare

/-!
# The unrestricted one-sided catalog and the genuine fixed prefix

At each length any finite family of sound responses can be realized
inside a sufficiently large initial segment of the actual clocked
catalog. The indices used in this identification depend on the length.
Their local implementations may likewise change.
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

open Uniform.Search (base)
variable {u : ℕ} {L : Set (List Bool)}

def Budget (m b : ℕ) :=
  ∀ x : List Bool, x.length = m → x ∉ sat.language → ∃ L, CanReject L m b x

def upper (m : ℕ) := Nat.size (3*(m+2)) * (m+1)

theorem budget_upper (m : ℕ) : Budget m (upper m) := by
  intro x hx hn
  let L : Set (List Bool) := {y | y ≠ x}
  refine ⟨L,?_,fun y _ hy h => hn (h ▸ hy),fun h => h rfl⟩
  refine ⟨0,Compare.State x,inferInstance,Compare.machine x,x.length+1,0,?_,?_⟩
  · intro y _
    simpa [MultiTapeTM.indicator,L] using Compare.test x y
  simp [costBits,snapshotBitBudget,Compare.State,Nat.card_eq_fintype_card,upper,hx]

def cost (m : ℕ) := Nat.find (show ∃ b, Budget m b from ⟨_,budget_upper m⟩)

theorem cost_le : cost m ≤ b ↔ Budget m b := by
  refine ⟨fun h => ?_,fun h => Nat.find_min' _ h⟩
  have hh : Budget m (cost m) := Nat.find_spec _
  intro x hx hn
  obtain ⟨L,hL,hp,he⟩ := hh _ hx hn
  exact ⟨L,hL.mono h,hp,he⟩

theorem below (m : ℕ) : cost m ≤ upper m := cost_le.mpr (budget_upper m)

theorem above (hm : start u ≤ m) : threshold m u ≤ cost m := by
  obtain ⟨x,hx,hn,hh⟩ := everywhere hm
  obtain ⟨L,hb,hp,he⟩ := (cost_le.mp (le_refl (cost m))) x hx hn
  exact (hh L hp he).trans (price_le.mpr hb)

def finite_slice (L : Set (List Bool)) (m : ℕ) : Set (List Bool) :=
  {x | if x.length = m then x ∈ L else x ∈ sat.language} ∩ Set.range (word m)

theorem finite_P (L : Set (List Bool)) (m : ℕ) : finite_slice L m ∈ P encBits :=
  ((Set.finite_range (word m)).subset Set.inter_subset_right).mem_P

theorem finite_eq {x : List Bool} (hx : x.length = m) :
    x ∈ finite_slice L m ↔ x ∈ L := by
  simp only [finite_slice,Set.mem_inter_iff,Set.mem_ofPred_eq,ite_eq_left hx]
  exact and_iff_left (includes m x hx.le)

theorem extend (h : Cheap L m b) : Cheap (finite_slice L m) m b := by
  obtain ⟨k,Q,hQ,M,T,S,hM,hc⟩ := h
  refine ⟨k,Q,hQ,M,T,S,?_,hc⟩
  intro x hx
  simpa only [MultiTapeTM.indicator,finite_eq hx] using hM x hx

theorem negative (hm : 203 ≤ m) : ∃ x : List Bool, x.length = m ∧ x ∉ sat.language := by
  obtain ⟨d,p,he,_,_⟩ := exact_length hm
  let i : Name d := ⟨0,Nat.two_pow_pos _⟩
  exact ⟨sample p i i,(sample_length _ _ _).trans he,by simp [sample_sat]⟩

theorem open_iff (hm : 203 ≤ m) : cost m ≤ b ↔ ∃ c, Covers c m b := by
  rw [cost_le]
  constructor
  · intro h
    obtain ⟨z,hz,hn⟩ := negative hm
    have pick (x : List Bool) (hx : x.length ≤ m) (hn' : x ∉ sat.language) :
        ∃ i, Protects i m ∧ x ∉ base i ∧ Cheap (base i) m b := by
      have hu : ∃ L, Cheap L m b ∧ Positive L m ∧ (x.length = m → x ∉ L) := by
        by_cases he : x.length = m
        · obtain ⟨L,hb,hp,hv⟩ := h x he hn'
          exact ⟨L,hb,hp,fun _ => hv⟩
        obtain ⟨L,hb,hp,_⟩ := h z hz hn
        exact ⟨L,hb,hp,fun hz => False.elim (he hz)⟩
      obtain ⟨L,hb,hp,hv⟩ := hu
      obtain ⟨i,hi⟩ := Uniform.Search.exhaustive (finite_P L m)
      refine ⟨i,?_,?_,hi.symm ▸ extend hb⟩
      · intro y hy hs
        rw [hi]
        refine ⟨?_,includes m y hy⟩
        change if y.length = m then y ∈ L else y ∈ sat.language
        split <;> solve | exact hp y (by assumption) hs | exact hs
      rw [hi]
      intro hh
      by_cases he : x.length = m
      · exact hv he ((finite_eq he).mp hh)
      exact hn' ((ite_eq_right he).mp hh.1)
    choose! i hi using pick
    obtain ⟨c,hc⟩ := (Set.finite_range (fun z => i (word m z))).bddAbove
    refine ⟨c,fun x hx hn => ?_⟩
    have hu : i x ≤ c := hc ⟨_,congrArg i (includes m x hx).choose_spec⟩
    exact ⟨⟨i x,hu.trans_lt Nat.lt_two_pow_self⟩,hi x hx hn⟩
  rintro ⟨c,hc⟩ x hx hn
  obtain ⟨i,hi,he,hb⟩ := hc x hx.le hn
  exact ⟨base i.val,hb,fun y hy => hi y hy.le,he⟩

end Census

end QGCT.Catalog.Split
