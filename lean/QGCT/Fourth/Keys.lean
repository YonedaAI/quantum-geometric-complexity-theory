module

public import QGCT.Fourth.Crossing

/-!
# The blank and one symbols each have a unique productive source
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}

def Small (d : Desc) := 4 ≤ d.table.length → toll d ≤ 61

theorem four_items {a b c e : Entry} (hs : Small d)
    (ha : a ∈ d.table) (hb : b ∈ d.table) (hc : c ∈ d.table) (he : e ∈ d.table)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) :
    base a + base b + base c + base e ≤ 61 := by
  have hl : ({e,a,b,c} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,ha,hb,hc,he]
  have hn := (card_le_card hl).trans (List.toFinset_card_le _)
  have ht := hs (by simpa [hab,hac,hbc,hea,heb,hec] using hn)
  have hh := sum_le_sum_of_subset_of_nonneg (f:=base) hl (by intros;omega)
  rw [add_comm]
  simpa [hab,hac,hbc,hea,heb,hec,add_assoc] using hh.trans ht

variable {b b' : Option ℕ} {a c e : Entry}
theorem takes.ne (ha : takes d b a) (hc : takes d b' c) (hb : b ≠ b') : a ≠ c := by
  rintro rfl
  exact hb (ha.1.2.1.symm.trans hc.1.2.1)

theorem takes.nonempty (h : takes d b a) (hd : ¬ limited d) : a.1.work ≠ [] :=
  fun he => hd (.inl (h.2.symm.trans (by rw [he]; rfl)))

theorem takes.blank (h : takes d none a) (hd : ¬ limited d) :
    11 ≤ base a ∧ (base a < 13 → quiet a.1) := by
  simp only [base,ite_eq_left h.1.2.2,price,ite_eq_right (h.nonempty hd),h.1.2.1]
  split <;> constructor <;> first | omega | (intro;assumption)

theorem takes.bit (h : takes d (some n) a) (hd : ¬ limited d) :
    15 + 4*n + moveFee a.2 = base a := by
  simp only [base,ite_eq_left h.1.2.2,price,ite_eq_right (h.nonempty hd),h.1.2.1]
  omega

theorem passes.price (h : passes d n a) (hd : ¬ limited d) : 17 + 4*n = base a := by
  rw [←h.1.bit hd,moveFee,ite_eq_left h.2.1]
  omega

theorem single_blank (ha : takes d none a) (he : takes d none e) (hd : ¬ limited d)
    (hh : base a + base e ≤ 23) : a.1 = e.1 := by
  obtain ⟨ha',qa⟩ := ha.blank hd
  obtain ⟨he',qe⟩ := he.blank hd
  obtain ⟨h₁,h₂⟩ := qa (by omega)
  obtain ⟨h₃,h₄⟩ := qe (by omega)
  rw [ha.2] at h₂
  rw [he.2] at h₄
  have hx := ha.1.2.1
  have hy := he.1.2.1
  exact (show ∀ x y : Key, x.state = y.state → x.input = y.input → x.work = y.work → x=y
    by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _ (h₁.trans h₃.symm) (hx.trans hy.symm) (h₂.trans h₄.symm)

structure Narrow (d : Desc) : Prop where
  blank : ∀ a e, takes d none a → takes d none e → a.1 = e.1
  one : ∀ a e, takes d (some 1) a → takes d (some 1) e → a = e
  moves : ∀ a, takes d (some 1) a → a.2.inputTape = .pos ∧ a.2.state ≠ none

theorem narrow {u : Entry} (hd : ¬ limited d) (hs : Small d)
    (ha : takes d none a) (hu : passes d 0 u) (hc : passes d 1 c) : Narrow d := by
  have hau := ha.ne hu.1 (by decide)
  have hac := ha.ne hc.1 (by decide)
  have huc := hu.1.ne hc.1 (by decide)
  have hb := hu.price hd
  have hh := hc.price hd
  have h₀ := (ha.blank hd).1
  have he (r) (hr : takes d (some 1) r) : r = c := by
    by_contra hn
    have := four_items hs ha.1.1 hu.1.1.1 hc.1.1.1 hr.1.1 hau hac huc
      (hr.ne ha (by decide)) (hr.ne hu.1 (by decide)) hn
    have := hr.bit hd
    omega
  have hk (r) (hr : takes d none r) : a.1 = r.1 := by
    by_cases h : r = a
    · rw [h]
    have := four_items hs ha.1.1 hu.1.1.1 hc.1.1.1 hr.1.1 hau hac huc h
      (hr.ne hu.1 (by decide)) (hr.ne hc.1 (by decide))
    exact single_blank ha hr hd (by omega)
  exact ⟨fun u v h h' => (hk _ h).symm.trans (hk _ h'),fun _ _ h h' => (he _ h).trans (he _ h').symm,
    fun r h => by rw [he _ h]; exact hc.2⟩

set_option exponentiation.threshold 500 in
theorem forced (hi : i+1 < 2^397) (h : Matches sat 4 i) (hd : ¬ limited (descAt i)) :
    Narrow (descAt i) := by
  obtain ⟨a,ha,hw,_⟩ := starts ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes)
  obtain ⟨b,hb⟩ := crossing h false
  obtain ⟨c,hc⟩ := crossing h true
  exact narrow hd (fun h' => ceiling hi hd h' h) (a:=a) ⟨ha,hw⟩ hb hc
end QGCT.Fourth
