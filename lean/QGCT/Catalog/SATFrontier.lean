module

public import QGCT.Catalog.SATLimit

/-!
# The two independent lower bounds for the original one-sided table

A large number of separate candidates can reduce the carried address
information. They cannot eliminate the information needed to specify a
useful machine. Even a menu selected without any finite index limit has
an asymptotic cost of one binary length per input bit.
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

variable {c u : ℕ} {I : Type*} [Fintype I]
open Uniform.Search (base)

def responses (L : I → Set (List Bool)) (d p b : ℕ) :=
  (univ.filter (fun a => Cheap (L a) (span d p) b ∧ Positive (L a) (span d p))).image
    (fun a => rejects d p (L a))

theorem response_bound (L : I → Set (List Bool)) (he : span d p = m) (hp : p ≤ 15)
    (hc : Fintype.card I ≤ 2^c)
    (H : ∀ i : Name d, ∃ a, CanReject (L a) m b (sample p i i)) :
    m*(m-219-16*c) ≤ 32*b := by
  subst m
  apply word_bound (responses L d p b) _ _ _ rfl hp
  · intro R hR
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hR
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
    exact of_positive h₁ h₂ rfl
  · exact card_image_le.trans (card_le_univ _ |>.trans hc)
  intro i
  obtain ⟨a,h₁,h₂,h₃⟩ := H i
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a,h₁,h₂⟩),
    mem_filter.mpr ⟨mem_univ _,h₃⟩⟩

theorem menu_negative (L : I → Set (List Bool)) (hc : Fintype.card I ≤ 2^c)
    (hb : 32*b < m*(m-219-16*c)) :
    ∃ x : List Bool, x.length = m ∧ x ∉ sat.language ∧ ∀ a, ¬ CanReject (L a) m b x := by
  have hm : 203 ≤ m := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ 219),Nat.zero_sub,mul_zero] at hb
    omega
  obtain ⟨d,p,he,hp,_⟩ := exact_length hm
  obtain ⟨i,hi⟩ := not_forall.mp (mt (response_bound L he hp hc) hb.not_ge)
  exact ⟨sample p i i,(sample_length _ _ _).trans he,by simp [sample_sat],
    fun a ha => hi ⟨a,ha⟩⟩

theorem priced_menu (H : Covers c m b) :
    m*(m-219-16*c) ≤ 32*b ∧ lower m ≤ b := by
  constructor
  · by_contra! hn
    obtain ⟨x,hx,hy,hz⟩ := menu_negative (fun i : Fin (2^c) => base i.val)
      (Fintype.card_fin _).le hn
    obtain ⟨i,hi,he,hb⟩ := H x hx.le hy
    exact hz i ⟨hb,fun y hy => hi y hy.le,he⟩
  refine (lower_cost _).trans (cost_le.mpr ?_)
  intro x hx hn
  obtain ⟨i,hi,he,hb⟩ := H x hx.le hn
  exact ⟨_,hb,fun y hy => hi y hy.le,he⟩

theorem near_optimal (H : Covers c m ((m+1)*(m.size+3))) :
    m ≤ 16*c+64*m.size+411 := by
  by_cases hm : 0 < m
  · apply Nat.le_of_mul_le_mul_left _ hm
    have hu := (priced_menu H).1
    have he : m ≤ (m-219-16*c)+(219+16*c) := by omega
    nlinarith only [hu,Nat.mul_le_mul_left m he,Nat.mul_le_mul_right (m.size+3)
      (show m+1 ≤ 2*m by omega)]
  omega

theorem price_versus_count (hm : 203 ≤ m) :
    (∃ c, Covers c m (cost m)) ∧
      (∀ c, Covers c m (cost m) → m ≤ 16*c + 64*m.size + 411) :=
  ⟨(open_iff hm).mp le_rfl,fun _ h => near_optimal (h.raise (upper_cost m))⟩

end Census

end QGCT.Catalog.Split
