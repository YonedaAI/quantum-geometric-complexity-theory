module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Exact SAT cutoffs through three bits

A successful two-bit description of length at most 160 must contain two
blank keys and one productive one key. The encoding bounds force equality
in all three row lengths. The mandatory bits in those rows, the six
possible orders and the least-significant-bit-first catalog then determine
the first successful index. The empty-input cutoff uses one row.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.ThirdCut

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (limited observed)
variable {i t : ℕ} {d : Desc} {a b e r : Entry}

def ending (a : Act) : ℕ :=
  extra a + if a.state = none then 0 else a.state.getD 0 + extra a

theorem suffix_fee (w : Bits) (h : Live (actDecoder.decode w)) :
    2+ending (actDecoder.decode w) ≤ (dropDelimited (dropDelimited w)).length := by
  let v := dropDelimited (dropDelimited w)
  have hh := suffix w h
  rw [ending]
  split
  · simpa using hh
  next hn =>
    obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hp,Option.getD_some]
    have h₁ : (dropDelimited v).length = p + 1 := sym_size hp
    have h₂ := rest_cost v (by omega)
    change _ ≤ v.length
    rw [extra]
    split
    next he =>
      have h₃ : (undelimit v).length = 1+1 := sym_size he
      omega
    omega

def charge (r : Entry) : ℕ := if Live r.2 then
  5 + keyFee r.1 + 4*r.1.state + moveFee r.2 + ending r.2 else 0
def bill (r : Entry) := charge r + 4*total r.2

lemma key_fee (w : Bits) :
    keyFee (keyDecoder.decode w) + 4*(keyDecoder.decode w).state ≤ 2*w.length := by
  change (match symDecoder.decode (undelimit (dropDelimited w)) with
    | none => if (frames (dropDelimited (dropDelimited w))).map symDecoder.decode = []
                then 0 else 6
    | some n => 6 + 4*n) + 4*(undelimit w).length ≤ _
  split
  · split
    · have := length_undelimit_add_dropDelimited_le w
      omega
    next h =>
      have hn : 0 < (dropDelimited (dropDelimited w)).length := by
        apply List.length_pos_iff.mpr
        intro he
        simp [he] at h
      have h₁ := rest_cost _ hn
      have h₂ := rest_cost w (by omega)
      omega
  next n h =>
    change 6 + 4*n + 4*(undelimit w).length ≤ 2*w.length
    have h₁ := sym_size h
    have h₂ := length_undelimit_add_dropDelimited_le (dropDelimited w)
    have h₃ := rest_cost w (by omega)
    omega

lemma raw_fee (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + moveFee (actDecoder.decode w) + ending (actDecoder.decode w) +
      4*total (actDecoder.decode w) ≤ w.length := by
  have h₁ := suffix_fee w h
  have h₂ := rest_cost (dropDelimited w) (by omega)
  have h₃ := rest_cost w (by omega)
  have h₄ := inside_total w
  rw [moveFee]
  split
  next he =>
    have hn : undelimit w ≠ [] := by
      change signDecoder.decode (undelimit w) = .pos at he
      intro hh
      rw [hh] at he
      contradiction
    have := List.length_pos_iff.mpr hn
    omega
  omega

lemma row_bound (w : Bits) : bill (row w) ≤ w.length := by
  have hk : keyFee (row w).1 + 4*(row w).1.state ≤ 2*(undelimit w).length := key_fee _
  rw [bill,charge]
  split
  next h =>
    have ha : 4 + moveFee (row w).2 + ending (row w).2 + 4*total (row w).2 ≤
        (dropDelimited w).length := raw_fee _ h
    have := rest_cost w (by omega)
    omega
  next hn =>
    have ha : additions (row w).2 ≤ (dropDelimited w).length := Fourth.inactive _ hn
    unfold additions at ha
    have := Turing.MultiTapeTM.length_dropDelimited_le w
    omega

lemma row_list (l : List Bits) :
    ∑ r ∈ (l.map row).toFinset, (2*bill r+1) ≤ 2*(l.map List.length).sum + l.length := by
  refine (list_sum (fun r => 2*bill r+1) _).trans ?_
  rw [List.map_map]
  induction l with
  | nil => simp
  | cons w t ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      Function.comp_apply]
    have := row_bound w
    omega

lemma gross (w : Bits) :
    let d := decodeDesc (undelimit w)
    d.table ≠ [] →
      2*(∑ r ∈ d.table.toFinset, (2*bill r+1)) + 2 + 4*d.tapes + 4*d.q₀ ≤ w.length := by
  let v := undelimit w
  let u := dropDelimited (dropDelimited v)
  change (frames u).map row ≠ [] →
    2*(∑ r ∈ ((frames u).map row).toFinset, (2*bill r+1)) + 2 +
      4*(undelimit v).length + 4*(undelimit (dropDelimited v)).length ≤ w.length
  intro h
  have hu : 0 < u.length := by
    apply List.length_pos_iff.mpr
    intro he
    simp [he] at h
  have h₁ := row_list (frames u)
  have h₂ := lengths u
  have h₃ : 2*(undelimit (dropDelimited v)).length + 1 + u.length ≤
      (dropDelimited v).length := rest_cost _ hu
  have h₄ := rest_cost v (by omega)
  have h₅ : 2*v.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  omega



def price (r : Entry) := 4*charge r + 2

def payment (d : Desc) := ∑ r ∈ d.table.toFinset, price r

lemma billing (hn : (descAt i).table ≠ []) :
    let d := descAt i
    payment d + 16*(∑ r ∈ d.table.toFinset, total r.2) + 2 + 4*d.tapes + 4*d.q₀ ≤
      (Ladner.word i).length := by
  let d := descAt i
  have hh : 2*(∑ r ∈ d.table.toFinset, (2*bill r+1)) + 2 + 4*d.tapes + 4*d.q₀ ≤
      (Ladner.word i).length := gross _ hn
  simp only [d,payment,price,bill,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh ⊢
  omega

lemma paid {A : Finset Entry} (ha : A ⊆ d.table.toFinset) :
    ∑ r ∈ A, price r ≤ payment d := sum_le_sum_of_subset ha

lemma blank_price (hr : takes d none r) :
    22 + 16*r.1.state + 4*extra r.2 + (if d.tapes = 0 then 0 else 24) ≤ price r := by
  have hw : r.1.work = [] ↔ d.tapes = 0 := by rw [←hr.2,List.length_eq_zero_iff]
  simp only [price,charge,ite_eq_left hr.1.2.2,keyFee,hr.1.2.1,hw,ending]
  split_ifs <;> omega

lemma bit_price {n : ℕ} (hr : takes d (some n) r) :
    46 + 16*n + 16*r.1.state + 4*moveFee r.2 + 4*ending r.2 = price r := by
  simp only [price,charge,ite_eq_left hr.1.2.2,keyFee,hr.1.2.1]
  omega

lemma empty_winner {c : SCfg} (hc : adequate d c) (hy : observed d [] t c []) :
    ∃ a, takes d none a ∧ a.2.output = some 1 := by
  induction t generalizing c with
  | zero => cases hy
  | succ t ih =>
    by_cases he : ∃ e, fires d c none e
    · obtain ⟨e,he⟩ := he
      have hh := (he.next (empty_at _)).mp hy
      cases ho : e.2.output with
      | none =>
        rw [ho] at hh
        exact ih (correct_width hc none e) hh
      | some j =>
        have hw : ∀ t c o, observed d [] t c (j::o) → j = 1 := by
          intro n
          induction n with
          | zero =>
            intro c o h
            exact (List.cons.inj (show j::o = [1] from congrArg Prod.fst h)).1
          | succ n hi =>
            intro c o h
            rw [observed,Function.iterate_succ_apply] at h
            exact hi (Universal.step d [] c).1 (o ++ (Universal.step d [] c).2.toList) h
        rw [ho] at hh
        exact ⟨e,he.takes hc,ho.trans (congrArg some (hw _ _ [] hh))⟩
    have hn := (Fourth.silent he (empty_at _)).mp hy
    contradiction

lemma pays_blank (ha : takes d none a) (ho : a.2.output = some 1) : 30 ≤ price a := by
  have hh := blank_price ha
  rw [extra,ite_eq_left ho] at hh
  omega

lemma short_budget (hi : i+1 < 2^161) (h : Matches sat 2 i) :
    payment (descAt i) ≤ 158 ∧ limited (descAt i) := by
  let d := descAt i
  have hw : (Ladner.word i).length ≤ 160 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  obtain ⟨a,ha⟩ := initial ((matched h (w:=[true,true]) (by decide)).mpr (pair_yes true))
  have hr : takes d (some 1) a := ha.takes (complete d)
  have hb := billing (i:=i) (List.ne_nil_of_mem hr.1.1)
  have hp := bit_price hr
  have hh : price a ≤ payment d := single_le_sum (f:=price) (fun _ _ => Nat.zero_le _)
    (List.mem_toFinset.mpr hr.1.1)
  dsimp only at hb
  unfold d at hh
  refine ⟨by omega,?_⟩
  by_contra hn
  have := all_ops hn
  omega

set_option exponentiation.threshold 500 in
lemma no_one (hi : i+1 < 2^161) (h : Matches sat 2 i) (t : ℕ) :
    ¬Accepts (descAt i) [1] t := by
  intro ht
  apply one_no true
  apply (matched h (w:=[true]) (by decide)).mp
  have hl := (short_budget hi h).2
  have ha : 5 ≤ i := by
    have := first_gap h
    have := Ladner.length_word_lt i
    omega
  have hs := Fourth.few_states (i:=i)
    (hi.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
  have hc : 60*(1+2) ≤ Ladner.clock i 1 :=
    le_trans (by decide : 60*(1+2) ≤ 4^5) (Nat.pow_le_pow_right (by decide) ha)
  apply (Transit.simulate_exact hl _ _).mp
  exact (Transit.reader _).shorten (Transit.safe_clock _ [1]) (by decide)
    ((Nat.mul_le_mul_right (1+2) hs).trans hc) ((Transit.simulate_exact hl _ _).mpr ht)

lemma time_small (h : Matches sat 2 i) (j : ℕ) : 3 ≤ Ladner.clock i j := by
  have ha : 2 ≤ i := by
    have := first_gap h
    have := Ladner.length_word_lt i
    omega
  exact le_trans (le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (by omega) 2))
    (Nat.pow_le_pow_right (by omega) ha)

lemma first_bit {t : ℕ} {c : SCfg} {o : List ℕ}
    (hc : adequate d c) (hp : c.inputPos ≤ 1)
    (hy : observed d [1,1] t c o) (hn : ¬observed d [1] t c o) :
    ∃ r, passes d 1 r := by
  induction t generalizing c o with
  | zero => exact (hn hy).elim
  | succ t ih =>
    let j := inputSymbol [1,1] c.inputPos
    have h₁ : inputSymbol [1,1] c.inputPos = j := rfl
    have h₂ : inputSymbol [1] c.inputPos = j := by
      unfold j
      generalize c.inputPos = p at *
      interval_cases p <;> rfl
    obtain ⟨r,hr⟩ : ∃ r, fires d c j r := by
      by_contra he
      exact hn ((Fourth.silent he h₂).mpr ((Fourth.silent he h₁).mp hy))
    have hy' := (hr.next h₁).mp hy
    have hn' := mt (hr.next h₂).mpr hn
    have hc' := correct_width hc j r
    by_cases he : (runAct c j r).inputPos ≤ 1
    · exact ih hc' he hy' hn'
    have hm : r.2.inputTape = .pos ∧ c.inputPos = 1 := by
      simp only [runAct] at he
      cases h : r.2.inputTape <;> rw [h] at he <;> simp only [moveInput] at he <;>
        (try split at he) <;> first | omega | exact ⟨rfl,by omega⟩
    have hs : r.2.state ≠ none := by
      intro h
      have hs : (runAct c j r).state = none := h
      apply hn'
      rw [observed,Function.iterate_fixed (stepOut_of_state_eq_none hs _) t] at hy' ⊢
      exact hy'
    have hv := hr.takes hc
    have hj : j = some 1 := by unfold j;rw [hm.2];rfl
    rw [hj] at hv
    exact ⟨r,hv,hm.1,hs⟩

lemma two_pay (ha : a ∈ d.table) (hb : b ∈ d.table) (hab : a ≠ b) :
    price a + price b ≤ payment d := by
  have hl : ({a,b} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb]
  simpa [hab] using paid hl

lemma three_pay (ha : a ∈ d.table) (hb : b ∈ d.table) (he : e ∈ d.table)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    price a + price b + price e ≤ payment d := by
  have hl : ({a,b,e} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb,he]
  simpa [hab,hae,hbe,add_assoc] using paid hl

lemma four_pay (ha : a ∈ d.table) (hb : b ∈ d.table) (he : e ∈ d.table) (hr : r ∈ d.table)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hra : r ≠ a) (hrb : r ≠ b) (hre : r ≠ e) :
    price a + price b + price e + price r ≤ payment d := by
  have hl : ({r,a,b,e} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,ha,hb,he,hr]
  rw [add_comm]
  simpa [hab,hae,hbe,hra,hrb,hre,add_assoc] using paid hl

lemma unique_one (hpay : payment d ≤ 158) (ha : takes d none a) (ho : a.2.output = some 1)
    (hb : passes d 1 b) {x : Entry} (hx : takes d (some 1) x) : x = b := by
  by_contra hn
  have h₁ := three_pay ha.1.1 hx.1.1 hb.1.1.1
    (ha.ne hx (by decide)) (ha.ne hb.1 (by decide)) hn
  have h₂ := bit_price hx
  have h₃ := bit_price hb.1
  rw [moveFee,ite_eq_left hb.2.1] at h₃
  have h₄ := pays_blank ha ho
  omega


/-- If there is only one productive blank key, the answer on 11
already forces acceptance of 1. Reusing a fresh source on the second
one cannot print twice. Leaving that source forces a silent halt. -/
lemma singleton (hd : Narrow d) {u : ℕ} (h₀ : Accepts d [] (u+2))
    (h₂ : Accepts d [1,1] (t+2)) : Accepts d [1] 3 := by
  obtain ⟨a,ha⟩ := initial h₀
  obtain ⟨b,hb⟩ := initial h₂
  change fires d (init d) none a at ha
  change fires d (init d) (some 1) b at hb
  let c := runAct (init d) (some 1) b
  have hc : adequate d c := correct_width (complete _) _ _
  have hp : c.inputPos = 2 := by
    rw [show c.inputPos = moveInput 1 (some 1) b.2.inputTape by rfl,
      (hd.moves _ (hb.takes (complete _))).1]
    rfl
  have hx : inputSymbol [1] c.inputPos = none := by rw [hp]; rfl
  have hy : inputSymbol [1,1] c.inputPos = some 1 := by rw [hp]; rfl
  have h := (hb.next (o:=[]) (t:=t+1)
    (by rfl : inputSymbol [1,1] (init d).inputPos = some 1)).mp h₂
  apply (hb.next (o:=[]) (t:=2)
    (by rfl : inputSymbol [1] (init d).inputPos = some 1)).mpr
  by_cases hf : fresh d c
  · have hw : b.2.output = none := by
      have hl := limit (((hb.again hf).next hy).mp h)
      cases he : b.2.output with
      | none => rfl
      | some j => simp [he] at hl
    obtain ⟨ho,hn⟩ := no_return hd ha h₀
    have hu := either hd ha hb (correct_width hc none a) (fun h => hn (erase_history h))
    apply ((ha.again hf).next hx).mpr
    exact (Fourth.silent hu rfl).mpr (by simp [ho,hw])
  have hu := either hd ha hb hc hf
  have hn : ¬∃ r, fires d c (some 1) r :=
    fun ⟨r,hr⟩ => hf (one_origin hd hb hr hc)
  exact (Fourth.silent hu rfl).mpr ((Fourth.silent hn hy).mp h)

lemma distinct_blank (ha : takes d none a) (hb : takes d none b) (hne : a.1 ≠ b.1)
    (ht : d.tapes = 0) : a.1.state ≠ b.1.state := by
  intro he
  have hw : a.1.work = [] := List.length_eq_zero_iff.mp (ha.2.trans ht)
  have hv : b.1.work = [] := List.length_eq_zero_iff.mp (hb.2.trans ht)
  exact hne ((show ∀ x y : Key, x.state = y.state → x.input = y.input →
      x.work = y.work → x = y by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _ he
      (ha.1.2.1.trans hb.1.2.1.symm) (hw.trans hv.symm))

lemma blank_pair (ha : takes d none a) (ho : a.2.output = some 1)
    (hb : takes d none b) (hne : a.1 ≠ b.1) :
    68 ≤ price a + price b := by
  have h₁ := blank_price ha
  have h₂ := blank_price hb
  rw [extra,ite_eq_left ho] at h₁
  by_cases ht : d.tapes = 0
  · have h₃ := distinct_blank ha hb hne ht
    omega
  rw [ite_eq_right ht] at h₁ h₂
  omega

/-- Forced behavior after the initial one. The two blank keys and
one moving row leave no productive row reading zero. -/
structure Form (d : Desc) (x : Entry) : Prop where
  first : fires d (init d) (some 1) x
  right : passes d 1 x
  answer : x.2.output = some 1
  zero : ∀ r, ¬takes d (some 0) r
  stop : ¬∃ r, fires d (runAct (init d) (some 1) x) (some 1) r

lemma outline (hi : i+1 < 2^161) (h : Matches sat 2 i) :
    let d := descAt i
    ∃ x a b, Form d x ∧ d.tapes = 0 ∧ d.q₀ = 0 ∧ x.2.state = some 1 ∧
      payment d = 158 ∧ (Ladner.word i).length = 160 ∧
      takes d none a ∧ a.2.output = some 1 ∧ takes d none b ∧ a.1 ≠ b.1 ∧
      x.1.state = 0 ∧ price x = 90 := by
  let d := descAt i
  have hp : payment d ≤ 158 := (short_budget hi h).1
  have h₀ : Accepts d [] (Ladner.clock i 0) := (matched h (w:=[]) (by simp)).mpr nil_yes
  have h₁ : Accepts d [1,0] (Ladner.clock i 2) :=
    (matched h (w:=[true,false]) (by decide)).mpr (pair_yes _)
  have h₂ : Accepts d [1,1] (Ladner.clock i 2) :=
    (matched h (w:=[true,true]) (by decide)).mpr (pair_yes _)
  have hn : ¬Accepts d [1] (Ladner.clock i 2) := no_one hi h _
  obtain ⟨a,ha,ho⟩ := empty_winner (t:=Ladner.clock i 0) (complete d) h₀
  obtain ⟨x,hx⟩ := first_bit (t:=Ladner.clock i 2) (o:=[]) (complete d)
    (show 1 ≤ 1 by decide) h₂ hn
  have hu : ∀ r, takes d (some 1) r → r=x := fun _ => unique_one hp ha ho hx
  have he : fires d (init d) (some 1) x := by
    obtain ⟨r,hr⟩ := initial h₂
    rw [←hu r (hr.takes (complete _))]
    exact hr
  obtain ⟨s,hs⟩ : ∃ s, Ladner.clock i 0 = s+2 :=
    ⟨Ladner.clock i 0-2,by have := time_small h 0;omega⟩
  obtain ⟨t,ht⟩ : ∃ t, Ladner.clock i 2 = t+2 :=
    ⟨Ladner.clock i 2-2,by have := time_small h 2;omega⟩
  rw [hs] at h₀
  rw [ht] at h₁ h₂
  obtain ⟨b,hb,hab⟩ : ∃ b, takes d none b ∧ a.1 ≠ b.1 := by
    by_contra! hh
    have hd : Narrow d := by
      refine ⟨fun e r he hr => (hh e he).symm.trans (hh r hr),
        fun r e hr he => (hu r hr).trans (hu e he).symm,?_⟩
      intro r hr
      rw [hu r hr]
      exact hx.2
    exact no_one hi h 3 (singleton hd h₀ h₂)
  have hab' : a ≠ b := fun h => hab (congrArg Prod.fst h)
  have hax := ha.ne hx.1 (by decide)
  have hbx := hb.ne hx.1 (by decide)
  have hc := three_pay ha.1.1 hb.1.1 hx.1.1.1 hab' hax hbx
  have hv := blank_pair ha ho hb hab
  have hw := bit_price hx.1
  rw [moveFee,ite_eq_left hx.2.1] at hw
  have hd : d.tapes = 0 := by
    by_contra hh
    have c₀ := blank_price ha
    have c₁ := blank_price hb
    rw [ite_eq_right hh] at c₀ c₁
    omega
  have hz : ∀ r, ¬takes d (some 0) r := by
    intro r hr
    have := four_pay ha.1.1 hb.1.1 hx.1.1.1 hr.1.1 hab' hax hbx
      (hr.ne ha (by decide)) (hr.ne hb (by decide)) (hr.ne hx.1 (by decide))
    have := bit_price hr
    omega
  let c := runAct (init d) (some 1) x
  have hpos : c.inputPos = 2 := by simp [c,runAct,moveInput,init,hx.2.1]
  have hcc : adequate d c := correct_width (complete d) _ _
  have hey := (he.next (t:=t+1) (o:=[]) (by rfl : inputSymbol [1,0] (init d).inputPos = some 1)).mp h₁
  have hno : ¬∃ r, fires d c (some 0) r := fun ⟨r,hr⟩ => hz r (hr.takes hcc)
  have hyes := (Fourth.silent hno (by rw [hpos];rfl : inputSymbol [1,0] c.inputPos = some 0)).mp hey
  have hout : x.2.output = some 1 := by
    cases ho' : x.2.output <;> simp [ho'] at hyes ⊢
    exact hyes
  have hstop : ¬∃ r, fires d c (some 1) r := by
    rintro ⟨r,hr⟩
    rw [hu r (hr.takes hcc)] at hr
    have hh := (he.next (t:=t+1) (o:=[])
      (by rfl : inputSymbol [1,1] (init d).inputPos = some 1)).mp h₂
    have hlim := limit ((hr.next (by rw [hpos];rfl :
      inputSymbol [1,1] c.inputPos = some 1)).mp hh)
    simp [hout] at hlim
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hx.2.2
  have hs₀ : x.1.state = d.q₀ := by
    obtain ⟨n,hn,hk,_⟩ := he
    rw [(locate_spec hk).2]
    exact (Option.some.inj (show some d.q₀ = some n from hn)).symm
  have hne : q ≠ d.q₀ := by
    intro hq'
    apply hstop
    refine ⟨x,he.again ⟨?_,?_⟩⟩
    · change x.2.state = _
      rw [hq,hq']
    have ht₀ : c.workTapes = [] :=
      List.length_eq_zero_iff.mp ((show c.workTapes.length = d.tapes from hcc).trans hd)
    rw [ht₀]
    simp [init,hd]
  rw [ending,extra,ite_eq_left hout,ite_eq_right hx.2.2,hq,Option.getD_some] at hw
  have hmin : payment d = 158 := by omega
  have hlen : (Ladner.word i).length ≤ 160 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have hbig := billing (i:=i) (List.ne_nil_of_mem ha.1.1)
  change payment d + _ + _ + _ + _ ≤ _ at hbig
  exact ⟨x,a,b,⟨he,hx,hout,hz,hstop⟩,hd,by omega,by rw [hq,show q=1 by omega],hmin,
    by omega,ha,ho,hb,hab,by omega,by omega⟩

lemma shape (hi : i+1 < 2^161) (h : Matches sat 2 i) :
    let d := descAt i
    ∃ x, Form d x ∧ d.tapes = 0 ∧ d.q₀ = 0 ∧ x.2.state = some 1 ∧
      payment d = 158 ∧ (Ladner.word i).length = 160 := by
  obtain ⟨x,_,_,hf,ht,hq,hx,hp,hw,_⟩ := outline hi h
  exact ⟨x,hf,ht,hq,hx,hp,hw⟩

lemma Form.reject {x : Entry} (hf : Form d x) (w : List ℕ) :
    ¬ Accepts d (0::w) (t+1) := by
  intro hy
  obtain ⟨r,hr⟩ := initial hy
  exact hf.zero _ (hr.takes (complete d))

lemma Form.accept {x : Entry} (hf : Form d x) (u : Bool) (w : List ℕ) :
    Accepts d (1::eBit u::w) (t+2) := by
  let c := runAct (init d) (some 1) x
  have hp : c.inputPos = 2 := by simp [c,runAct,moveInput,init,hf.right.2.1]
  have he : ¬∃ r, fires d c (some (eBit u)) r := by
    cases u with
    | false => exact fun ⟨r,hr⟩ => hf.zero _ (hr.takes (correct_width (complete d) (some 1) x))
    | true => exact hf.stop
  apply (hf.first.next (t:=t+1) (o:=[])
    (by rfl : inputSymbol (1::eBit u::w) (init d).inputPos = some 1)).mpr
  apply (Fourth.silent he (by rw [hp];rfl :
    inputSymbol (1::eBit u::w) c.inputPos = some (eBit u))).mpr
  simp [hf.answer]

/-- The short descriptions matching all two-bit tests agree on every
binary input, including inputs longer than the cutoff. -/
theorem language (hi : i+1 < 2^161) (h : Matches sat 2 i) (w : List Bool) :
    w ∈ QGCT.Uniform.Search.base i ↔ w = [] ∨ ∃ u xs, w = true::u::xs := by
  obtain ⟨x,hf,_⟩ := shape hi h
  change pIndexed (i,w) = true ↔ _
  rw [matching_bit]
  obtain ⟨t,ht⟩ : ∃ t, Ladner.clock i w.length = t+2 :=
    ⟨Ladner.clock i w.length-2,by have := time_small h w.length;omega⟩
  match w with
  | [] => exact iff_of_true ((matched h (w:=[]) (by simp)).mpr nil_yes) (.inl rfl)
  | false::w =>
    rw [ht]
    exact iff_of_false (hf.reject _) (by simp)
  | [true] => exact iff_of_false (no_one hi h _) (by simp)
  | true::u::w =>
    rw [ht]
    exact iff_of_true (hf.accept u _) (.inr ⟨u,w,rfl⟩)

theorem extend (hi : i+1 < 2^161) (h : Matches sat 2 i) : Matches sat 3 i := by
  intro w hw
  by_cases he : w.length ≤ 2
  · exact h w he
  rw [language hi h w]
  match w with
  | [] | [_] | [_,_] => simp at he
  | false::w => exact iff_of_false (by simp) (starts_false w)
  | [true,b,c] => exact iff_of_true (by simp) (three b c)
  | _::_::_::_::_ => simp at hw; omega

theorem lower : 2^160 ≤ cutoff sat 2 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 2
  have hh : i.val+1 < 2^161 := lt_of_le_of_lt i.isLt through_two
  obtain ⟨_,_,_,_,_,_,hw⟩ := shape hh hi
  have := Ladner.two_pow_length_word_le i.val
  rw [hw] at this
  exact this.trans i.isLt

theorem equal : cutoff sat 2 = cutoff sat 3 := by
  refine le_antisymm (cutoff_mono sat (by decide)) ((cutoff_le _ _ _).mpr ?_)
  obtain ⟨i,hi⟩ := at_cutoff sat 2
  exact ⟨i,extend (lt_of_le_of_lt i.isLt through_two) hi⟩

theorem band : 2^160 ≤ cutoff sat 3 ∧ cutoff sat 3 < 2^161 := by
  rw [←equal]
  exact ⟨lower,through_two⟩

/-- Under the exact budget the blank response printing one must be
the initial one. Otherwise every productive blank response at state
zero spends only 22 and can never reach the printing state. -/
lemma initial_print {x : Entry} (hp : payment d = 158) (hx : passes d 1 x)
    (hxp : price x = 90) (ha : takes d none a) (ho : a.2.output = some 1)
    {c : SCfg} (hc : adequate d c) (hq : c.state = some 0) (hy : observed d [] t c []) :
    a.1.state = 0 := by
  by_contra hn
  have h₁ := blank_price ha
  rw [extra,ite_eq_left ho] at h₁
  induction t generalizing c with
  | zero => cases hy
  | succ t ih =>
    obtain ⟨r,hr⟩ : ∃ r, fires d c none r := by
      by_contra hh
      have := (Fourth.silent hh (empty_at _)).mp hy
      contradiction
    have hq' : r.1.state = 0 := by
      obtain ⟨q,he,hr,_⟩ := hr
      rw [(locate_spec hr).2]
      exact Option.some.inj (he.symm.trans hq)
    have ht := hr.takes hc
    have hra : a ≠ r := by intro hh;rw [hh,hq'] at hn;contradiction
    have hh := three_pay ha.1.1 ht.1.1 hx.1.1.1 hra (ha.ne hx.1 (by decide))
      (ht.ne hx.1 (by decide))
    have hv := (hr.next (empty_at _)).mp hy
    have h₂ := blank_price ht
    have h₃ : price r ≤ 22 := by omega
    cases he : r.2.output with
    | none =>
      have hl := ht.1.2.2.resolve_right (not_not.mpr he)
      obtain ⟨q,hs⟩ := Option.ne_none_iff_exists'.mp hl
      rw [price,charge,ite_eq_left ht.1.2.2,ending,ite_eq_right hl,hs,Option.getD_some] at h₃
      rw [he] at hv
      exact ih (correct_width hc none r) (hs.trans (by rw [show q=0 by omega])) hv
    | some j =>
        have hw : ∀ t c o, observed d [] t c (j::o) → j = 1 := by
          intro n
          induction n with
          | zero =>
            intro c o h
            exact (List.cons.inj (show j::o = [1] from congrArg Prod.fst h)).1
          | succ n hi =>
            intro c o h
            rw [observed,Function.iterate_succ_apply] at h
            exact hi (Universal.step d [] c).1 (o ++ (Universal.step d [] c).2.toList) h
        rw [he] at hv
        have ho' := he.trans (congrArg some (hw _ _ [] hv))
        have := pays_blank ht ho'
        omega

section Encoding

set_option maxRecDepth 4096

def LEbits (u v : Bits) := List.Forall₂ (fun p q => p=true → q=true) u v

lemma LEbits.index {u v : Bits} (h : LEbits u v) : Ladner.index u ≤ Ladner.index v := by
  rw [Ladner.index,Ladner.index]
  apply Nat.sub_le_sub_right
  induction h with
  | nil => exact le_rfl
  | @cons p q u v he _ ih =>
    cases p <;> cases q <;> simp [Nat.bit] at he ⊢ <;> omega

lemma LEbits.frame {u v : Bits} (h : LEbits u v) : LEbits (delimit u) (delimit v) := by
  induction h with
  | nil => exact .cons id .nil
  | cons he _ ih => exact .cons id (.cons he ih)

lemma LEbits.stop {u v : Bits} (h : LEbits u v) : LEbits (tag u) (tag v) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons id (.cons he ih)

lemma LEbits.add {u v x y : Bits} (h : LEbits u v) (k : LEbits x y) :
    LEbits (u++x) (v++y) := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he ih

lemma LEbits.zero (w : Bits) {n : ℕ} (h : w.length = n) :
    LEbits (List.replicate n false) w := by
  subst n
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (by simp) ih

lemma unframe (w : Bits) (h : 0 < (dropDelimited w).length) :
    w = delimit (undelimit w) ++ dropDelimited w := by
  induction w using List.twoStepInduction with
  | nil => contradiction
  | singleton b => cases b <;> contradiction
  | cons_cons b x w ih _ =>
    cases b
    · rfl
    exact congrArg (fun l => true::x::l) (ih h)

lemma unpacked (w : Bits) (h : 2*(undelimit w).length = w.length) :
    w = tag (undelimit w) := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> contradiction
  | cons_cons b x w ih _ =>
    cases b
    · simp [undelimit] at h
    simp only [undelimit,List.length_cons] at h
    exact congrArg (fun l => true::x::l) (ih (by omega))


def finalBits : Bits := delimit [true,false] ++ [false,false,false,false]

lemma key_min (w : Bits) (hn : (keyDecoder.decode w).input = some 1)
    (hl : w.length = 5) : LEbits [false,true,false,true,false] w := by
  have hh : (undelimit (dropDelimited w)).length = 2 := sym_size hn
  have h₁ := length_undelimit_add_dropDelimited_le (dropDelimited w)
  have h₂ := rest_cost w (by omega)
  have hz : undelimit w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [unframe w (by omega),hz,unpacked (dropDelimited w) (by omega)]
  exact .cons (by simp) (LEbits.zero _ hh).stop

lemma halt_min (w : Bits) (ho : (actDecoder.decode w).output = some 1)
    (hl : w.length = 6) : LEbits [false,false,true,false,true,false] w := by
  have hh : (undelimit (dropDelimited (dropDelimited w))).length = 2 := sym_size ho
  have h₁ := length_undelimit_add_dropDelimited_le (dropDelimited (dropDelimited w))
  have h₂ := rest_cost (dropDelimited w) (by omega)
  have h₃ := rest_cost w (by omega)
  have hz : undelimit w = [] := List.length_eq_zero_iff.mp (by omega)
  have hz' : undelimit (dropDelimited w) = [] := List.length_eq_zero_iff.mp (by omega)
  rw [unframe w (by omega),hz,unframe (dropDelimited w) (by omega),hz',
    unpacked (dropDelimited (dropDelimited w)) (by omega)]
  exact .cons (by simp) (.cons (by simp) (LEbits.zero _ hh).stop)

lemma advance_min (w : Bits) (ho : (actDecoder.decode w).output = some 1)
    (hs : (actDecoder.decode w).state = some 1) (hp : (actDecoder.decode w).inputTape = .pos)
    (hl : w.length = 11) : LEbits [true,true,false,false,true,false,true,false,false,false,false] w := by
  have hh : (undelimit (dropDelimited (dropDelimited w))).length = 2 := sym_size ho
  have ht : (dropDelimited (dropDelimited (dropDelimited w))).length = 2 := sym_size hs
  have h₁ := rest_cost (dropDelimited (dropDelimited w)) (by omega)
  have h₂ := rest_cost (dropDelimited w) (by omega)
  have h₃ := rest_cost w (by omega)
  have hg : 0 < (undelimit w).length := by
    apply List.length_pos_iff.mpr
    intro he
    change signDecoder.decode (undelimit w) = .pos at hp
    rw [he] at hp
    contradiction
  have hm : undelimit w = [true] := by
    obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show (undelimit w).length = 1 by omega)
    change signDecoder.decode (undelimit w) = .pos at hp
    rw [hb] at hp ⊢
    cases b
    · contradiction
    rfl
  have hz : undelimit (dropDelimited w) = [] := List.length_eq_zero_iff.mp (by omega)
  rw [unframe w (by omega),hm,unframe (dropDelimited w) (by omega),hz,
    unframe (dropDelimited (dropDelimited w)) (by omega)]
  exact .cons id (.cons id (.cons (by simp) (.cons (by simp)
    ((LEbits.zero _ hh).frame.add (LEbits.zero _ ht)))))

lemma min_A (w : Bits) (h : row w = a) (ha : takes d none a)
    (ho : a.2.output = some 1) (hl : w.length = 7) : LEbits answer w := by
  subst a
  have hv : 4 + moveFee (row w).2 + additions (row w).2 ≤ (dropDelimited w).length :=
    Fourth.active _ ha.1.2.2
  rw [additions,extra,ite_eq_left ho] at hv
  have ht := rest_cost w (by omega)
  have hk : undelimit w = [] := List.length_eq_zero_iff.mp (by omega)
  have hx := halt_min (dropDelimited w) ho (by omega)
  rw [unframe w (by omega),hk]
  exact .cons (by simp) hx

lemma min_B (w : Bits) (h : row w = b) (hb : takes d none b)
    (hs : b.1.state = 1) (hl : w.length = 9) : LEbits finalBits w := by
  subst b
  have hv : 4 + moveFee (row w).2 + additions (row w).2 ≤ (dropDelimited w).length :=
    Fourth.active _ hb.1.2.2
  have ht := rest_cost w (by omega)
  have hk := length_undelimit_add_dropDelimited_le (undelimit w)
  change (undelimit (undelimit w)).length = 1 at hs
  have hy : LEbits [true,false] (undelimit w) := by
    rw [unpacked (undelimit w) (by omega)]
    exact (LEbits.zero _ hs).stop
  rw [unframe w (by omega)]
  exact hy.frame.add (LEbits.zero _ (show (dropDelimited w).length = 4 by omega))

lemma min_X (w : Bits) (h : row w = e) (he : Form d e)
    (hs : e.2.state = some 1) (hl : w.length = 22) : LEbits advanceBits w := by
  subst e
  have hk : keyFee (row w).1 ≤ 2*(undelimit w).length := key_size _
  simp only [keyFee,he.right.1.1.2.1] at hk
  have hv : 4 + moveFee (row w).2 + ending (row w).2 + 4*total (row w).2 ≤
      (dropDelimited w).length := raw_fee _ he.right.1.1.2.2
  rw [ending,extra,ite_eq_left he.answer,ite_eq_right he.right.2.2,hs,Option.getD_some,
    moveFee,ite_eq_left he.right.2.1] at hv
  have ht := rest_cost w (by omega)
  have h₁ := key_min (undelimit w) he.right.1.1.2.1 (by omega)
  have h₂ := advance_min (dropDelimited w) he.answer hs he.right.2.1 (by omega)
  rw [unframe w (by omega)]
  exact h₁.frame.add h₂
lemma three_only {l : List Bits} {A B X : Bits} (ha : A ∈ l) (hb : B ∈ l) (hx : X ∈ l)
    (hab : A ≠ B) (hax : A ≠ X) (hbx : B ≠ X)
    (hl : 2*(l.map List.length).sum + l.length ≤ 79)
    (la : 7 ≤ A.length) (lb : 9 ≤ B.length) (lx : 22 ≤ X.length) :
    A.length = 7 ∧ B.length = 9 ∧ X.length = 22 ∧
      2*(l.map List.length).sum + l.length = 79 ∧ l.Perm [A,B,X] := by
  let L := ((l.erase A).erase B).erase X
  have hb' : B ∈ l.erase A := (List.mem_erase_of_ne hab.symm).mpr hb
  have hx' : X ∈ (l.erase A).erase B :=
    (List.mem_erase_of_ne hbx.symm).mpr ((List.mem_erase_of_ne hax.symm).mpr hx)
  have hp : l.Perm (A::B::X::L) :=
    (List.perm_cons_erase ha).trans <| .cons A <|
      (List.perm_cons_erase hb').trans <| .cons B (List.perm_cons_erase hx')
  have h₁ := (hp.map List.length).sum_eq
  have h₂ := hp.length_eq
  simp only [List.map_cons,List.sum_cons,List.length_cons] at h₁ h₂
  have he : L = [] := List.length_eq_zero_iff.mp (by omega)
  rw [he] at hp
  exact ⟨by omega,by omega,by omega,by omega,hp⟩

def pairpack (u v x : Bits) := tag (false::false::(delimit u ++ (delimit v ++ tag x)))

lemma unpack_three {w u v x : Bits} (hf : frames w = [u,v,x])
    (hl : 2*((frames w).map List.length).sum + (frames w).length = w.length+1) :
    w = delimit u ++ (delimit v ++ tag x) := by
  have hw : w ≠ [] := by intro h; simp [h] at hf
  rw [frames_of_ne_nil hw,List.cons.injEq] at hf
  obtain ⟨rfl,hf⟩ := hf
  let s := dropDelimited w
  have hs : s ≠ [] := by intro h; change frames s = [v,x] at hf; simp [h] at hf
  change frames s = [v,x] at hf
  rw [frames_of_ne_nil hs,List.cons.injEq] at hf
  obtain ⟨rfl,hf⟩ := hf
  let t := dropDelimited s
  have ht : t ≠ [] := by intro h; change frames t = [x] at hf; simp [h] at hf
  change frames t = [x] at hf
  have hx : undelimit t = x := by rw [frames_of_ne_nil ht] at hf;exact (List.cons.inj hf).1
  subst x
  have h₁ : 2*(undelimit w).length+1+s.length ≤ w.length := rest_cost _ (List.length_pos_iff.mpr hs)
  have h₂ : 2*(undelimit s).length+1+t.length ≤ s.length := rest_cost _ (List.length_pos_iff.mpr ht)
  have h₃ := length_undelimit_add_dropDelimited_le t
  rw [frames_of_ne_nil hw] at hl
  change 2*(((undelimit w)::frames s).map List.length).sum + ((undelimit w)::frames s).length =
    w.length+1 at hl
  have he : frames s = [undelimit s,undelimit t] := by rw [frames_of_ne_nil hs];exact congrArg (List.cons (undelimit s)) hf
  rw [he] at hl
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_cons,List.length_nil] at hl
  calc
    w = delimit (undelimit w) ++ s := unframe _ (List.length_pos_iff.mpr hs)
    _ = _ := by
      congr 1
      exact (unframe s (List.length_pos_iff.mpr ht)).trans
        (congrArg (delimit (undelimit s) ++ ·) (unpacked t (by omega)))
def optimum := pairpack answer advanceBits finalBits

lemma pair_less {A B X a b x : Bits}
    (ha : LEbits a A) (hb : LEbits b B) (hx : LEbits x X) :
    Ladner.index (pairpack a b x) ≤ Ladner.index (pairpack A B X) := by
  apply LEbits.index
  apply LEbits.stop
  exact .cons (by simp) (.cons (by simp) (ha.frame.add (hb.frame.add hx.stop)))

lemma order_three {l : List Bits} {A B X : Bits} (hp : l.Perm [A,B,X]) (hab : A ≠ B) (hax : A ≠ X) (hbx : B ≠ X) :
    l = [A,B,X] ∨ l = [A,X,B] ∨ l = [B,A,X] ∨ l = [B,X,A] ∨ l = [X,A,B] ∨
      l = [X,B,A] := by
  have hl := hp.length_eq
  have ha := hp.symm.mem_iff.mp (show A ∈ [A,B,X] by simp)
  have hb := hp.symm.mem_iff.mp (show B ∈ [A,B,X] by simp)
  have hx := hp.symm.mem_iff.mp (show X ∈ [A,B,X] by simp)
  match l with
  | [a,b,c] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hx
    grind
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

set_option maxHeartbeats 800000 in
lemma order_min : Ladner.index optimum ≤ Ladner.index (pairpack answer finalBits advanceBits) ∧
    Ladner.index optimum ≤ Ladner.index (pairpack finalBits answer advanceBits) ∧
    Ladner.index optimum ≤ Ladner.index (pairpack finalBits advanceBits answer) ∧
    Ladner.index optimum ≤ Ladner.index (pairpack advanceBits answer finalBits) ∧
    Ladner.index optimum ≤ Ladner.index (pairpack advanceBits finalBits answer) := by decide
lemma arrangement {A B X u w : Bits} (hA : LEbits answer A) (hB : LEbits finalBits B)
    (hX : LEbits advanceBits X) (hp : (frames u).Perm [A,B,X])
    (hab : A ≠ B) (hax : A ≠ X) (hbx : B ≠ X)
    (hl : 2*((frames u).map List.length).sum + (frames u).length = u.length+1)
    (hw : w = tag (false::false::u)) :
    Ladner.index optimum ≤ Ladner.index w := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := order_min
  have he {a b x : Bits} (h : frames u = [a,b,x]) : w = pairpack a b x := by
    rw [hw,unpack_three h hl]
    rfl
  rcases order_three hp hab hax hbx with h|h|h|h|h|h <;> rw [he h]
  · exact h₁.trans (pair_less hA hB hX)
  · exact pair_less hA hX hB
  · exact h₂.trans (pair_less hB hA hX)
  · exact h₃.trans (pair_less hB hX hA)
  · exact h₄.trans (pair_less hX hA hB)
  exact h₅.trans (pair_less hX hB hA)

lemma extract_frames (w : Bits) (hw : w.length = 160)
    (ha : a ∈ (decodeDesc (undelimit w)).table)
    (hb : b ∈ (decodeDesc (undelimit w)).table)
    (hx : e ∈ (decodeDesc (undelimit w)).table)
    (hab : a ≠ b) (hax : a ≠ e) (hbx : b ≠ e)
    (la : 30 ≤ price a) (lb : 38 ≤ price b) (lx : 90 ≤ price e)
    (ha' : takes d none a) (ho : a.2.output = some 1)
    (hb' : takes d none b) (hs : b.1.state = 1)
    (hx' : Form d e) (ht : e.2.state = some 1) :
    Ladner.index optimum ≤ Ladner.index w := by
  let v := undelimit w
  let u := dropDelimited (dropDelimited v)
  let l := frames u
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp (show a ∈ l.map row from ha)
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (show b ∈ l.map row from hb)
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp (show e ∈ l.map row from hx)
  have neAB : A ≠ B := fun h => hab (congrArg row h)
  have neAX : A ≠ X := fun h => hax (congrArg row h)
  have neBX : B ≠ X := fun h => hbx (congrArg row h)
  have cap (q : Bits) : price (row q) ≤ 4*q.length+2 := by
    have hh := row_bound q
    unfold price bill at *
    omega
  have hh₁ := cap A
  have hh₂ := cap B
  have hh₃ := cap X
  have hu : 0 < u.length := by
    apply List.length_pos_iff.mpr
    intro hn
    simp [l,hn] at hA
  have h₁ : 2*v.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  have h₂ : 2*(undelimit (dropDelimited v)).length + 1 + u.length ≤
      (dropDelimited v).length := rest_cost _ hu
  have h₃ := rest_cost v (by omega)
  have h₄ : 2*(l.map List.length).sum + l.length ≤ u.length+1 := lengths _
  obtain ⟨ka,kb,kx,kh,kp⟩ := three_only hA hB hX neAB neAX neBX
    (by omega) (by omega) (by omega) (by omega)
  apply arrangement (w:=w) (u:=u) (min_A _ rfl ha' ho ka) (min_B _ rfl hb' hs kb)
    (min_X _ rfl hx' ht kx) kp neAB neAX neBX
  · change 2*(l.map List.length).sum + l.length = u.length+1
    omega
  have h₅ : undelimit v = [] := List.length_eq_zero_iff.mp (by omega)
  have h₆ : undelimit (dropDelimited v) = [] := List.length_eq_zero_iff.mp (by omega)
  have hv : v = false::false::u := by
    calc
      v = delimit (undelimit v) ++ dropDelimited v := unframe _ (by omega)
      _ = _ := by
        rw [h₅,unframe (dropDelimited v) hu,h₆]
        rfl
  exact (unpacked w (show 2*v.length = w.length from by omega)).trans (congrArg tag hv)

theorem least_index (hi : i+1 < 2^161) (h : Matches sat 2 i) : Ladner.index optimum ≤ i := by
  let d := descAt i
  obtain ⟨x,a,b,hf,ht,h₀,hx,hp,hw,ha,ho,hb,hn,_,hx'⟩ := outline hi h
  have hy : Accepts d [] (Ladner.clock i 0) := (matched h (w:=[]) (by simp)).mpr nil_yes
  have hl := initial_print hp hf.right hx' ha ho (complete d)
    (show some d.q₀ = some 0 by rw [h₀]) (t:=Ladner.clock i 0) hy
  have hs := distinct_blank ha hb hn ht
  have hab : a ≠ b := fun h => hn (congrArg Prod.fst h)
  have hax := ha.ne hf.right.1 (by decide)
  have hbx := hb.ne hf.right.1 (by decide)
  have h₁ := pays_blank ha ho
  have h₂ := blank_price hb
  have h₃ := three_pay ha.1.1 hb.1.1 hf.right.1.1.1 hab hax hbx
  have hh := extract_frames (Ladner.word i) hw ha.1.1 hb.1.1 hf.right.1.1.1 hab hax hbx
    h₁ (by omega) hx'.ge ha ho hb (by omega) hf hx
  rwa [Ladner.index_word] at hh
/-- Sending the singleton path back to state zero on the trailing
blank produces a second one. That path therefore rejects, using the
least possible final row. -/
def restartBlank : Entry := (⟨1,none,[]⟩,⟨0,[],none,some 0⟩)

def witness : Desc := ⟨0,0,[yesBlank,advance,restartBlank]⟩

theorem final_row : row finalBits = restartBlank := by
  simp only [row,finalBits,Decoder.pair,undelimit_delimit_append,
    dropDelimited_delimit_append,keyDecoder,actDecoder,Decoder.map,Decoder.list,
    undelimit,dropDelimited,frames_nil,List.map_nil]
  rfl

theorem decode_optimum : descAt (Ladner.index optimum) = witness := by
  rw [descAt,Ladner.word_index,optimum,pairpack,unpack,decode,frame,frame,last_frame _ (by decide)]
  simp only [List.map_cons,List.map_nil,answer_row,advance_row,final_row,witness]

theorem witness_correct (w : List Bool) (hw : w.length ≤ 2) (t : ℕ) (ht : 3 ≤ t) :
    Accepts witness (w.map eBit) t ↔ w ∈ sat.language := by
  obtain ⟨s,rfl⟩ : ∃ s, t = s+3 := ⟨t-3,by omega⟩
  have hi : ((stepOut witness (w.map eBit))^[3] (init witness,[])).1.state = none := by
    match w with
    | [] | false::_ | [true] | true::false::_ | true::true::_ => rfl
  rw [Accepts,simulate,Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none hi _) s]
  match w with
  | [] => exact iff_of_true rfl nil_yes
  | [false] | [true] => exact iff_of_false (by intro h; cases h) (one_no _)
  | [false,u] => exact iff_of_false (by intro h; cases h) (pair_no _)
  | [true,u] => exact iff_of_true (by cases u <;> rfl) (pair_yes u)
  | _::_::_::_ => simp at hw

theorem value : Ladner.index optimum + 1 =
    2143535781198407307336898788443777419426918266741 := by decide

theorem optimum_matches : Matches sat 2 (Ladner.index optimum) := by
  intro w hw
  change pIndexed (Ladner.index optimum,w) = true ↔ _
  rw [matching_bit,decode_optimum]
  have hi : 2 ≤ Ladner.index optimum := by have := value;omega
  apply witness_correct _ hw
  exact le_trans (le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (by omega) 2))
    (Nat.pow_le_pow_right (by omega) hi)

theorem exact_pair : cutoff sat 2 = Ladner.index optimum + 1 := by
  apply le_antisymm
  · exact (cutoff_le _ _ _).mpr ⟨⟨_,Nat.lt_succ_self _⟩,optimum_matches⟩
  obtain ⟨i,hi⟩ := at_cutoff sat 2
  have hh := least_index (lt_of_le_of_lt i.isLt through_two) hi
  exact Nat.lt_of_le_of_lt hh i.isLt

theorem exact_value :
    cutoff sat 2 = 2143535781198407307336898788443777419426918266741 ∧
    cutoff sat 3 = 2143535781198407307336898788443777419426918266741 := by
  rw [←equal,exact_pair,value]
  exact ⟨rfl,rfl⟩
end Encoding

section Empty

/-- The same pricing argument has a one-frame form when only the
response on the empty input is prescribed. -/
lemma first_index (hi : i+1 < 2^33) (h : Matches sat 0 i) : Ladner.index tinyBits ≤ i := by
  let w := Ladner.word i
  let v := undelimit w
  let u := dropDelimited (dropDelimited v)
  let l := frames u
  have hw : w.length ≤ 32 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have hy : Accepts (descAt i) [] (Ladner.clock i 0) := (matched h (w:=[]) (by simp)).mpr nil_yes
  obtain ⟨a,ha,ho⟩ := empty_winner (t:=Ladner.clock i 0) (complete _) hy
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp (show a ∈ l.map row from ha.1.1)
  have h₀ := pays_blank ha ho
  have hb := row_bound A
  unfold price at h₀
  unfold bill at hb
  have hu : 0 < u.length := by
    apply List.length_pos_iff.mpr
    intro hn
    simp [l,hn] at hA
  have h₁ : 2*v.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  have h₂ : 2*(undelimit (dropDelimited v)).length + 1 + u.length ≤
      (dropDelimited v).length := rest_cost _ hu
  have h₃ := rest_cost v (by omega)
  have h₄ : 2*(l.map List.length).sum + l.length ≤ u.length+1 := lengths _
  have hp := List.perm_cons_erase hA
  have hs := (hp.map List.length).sum_eq
  have hl := hp.length_eq
  simp only [List.map_cons,List.sum_cons,List.length_cons] at hs hl
  have ka : A.length = 7 := by omega
  have hk := min_A _ rfl ha ho ka
  have he : l = [A] := by
    rw [show l.erase A = [] from List.length_eq_zero_iff.mp (by omega)] at hp
    exact List.perm_singleton.mp hp
  have ha' : undelimit u = A := by
    change frames u = [A] at he
    rw [frames_of_ne_nil (List.length_pos_iff.mp hu)] at he
    exact (List.cons.inj he).1
  have h₅ : undelimit v = [] := List.length_eq_zero_iff.mp (by omega)
  have h₆ : undelimit (dropDelimited v) = [] := List.length_eq_zero_iff.mp (by omega)
  have hv : v = false::false::tag A := by
    calc
      v = delimit (undelimit v) ++ dropDelimited v := unframe _ (by omega)
      _ = _ := by
        rw [h₅,unframe (dropDelimited v) hu,h₆]
        change false::false::u = _
        exact congrArg (fun z => false::false::z) ((unpacked u (by rw [ha'];omega)).trans
          (congrArg tag ha'))
  have hz : LEbits tinyBits w := by
    rw [unpacked w (show 2*v.length = w.length from by omega)]
    change LEbits tinyBits (tag v)
    rw [hv]
    exact LEbits.stop (.cons (by simp) (.cons (by simp) hk.stop))
  have hh := hz.index
  unfold w at hh
  rwa [Ladner.index_word] at hh

theorem first_matches : Matches sat 1 (Ladner.index tinyBits) := by
  intro w hw
  change pIndexed (Ladner.index tinyBits,w) = true ↔ _
  rw [matching_bit,tiny_decoded,tiny_right _ _ (Ladner.one_le_clock _ _)]
  match w with
  | [] => exact iff_of_true rfl nil_yes
  | [b] => exact iff_of_false (List.cons_ne_nil _ _) (one_no b)
  | _::_::_ => simp at hw

theorem exact_empty : cutoff sat 0 = 6434027381 ∧ cutoff sat 1 = 6434027381 := by
  have hle : cutoff sat 1 ≤ Ladner.index tinyBits + 1 :=
    (cutoff_le _ _ _).mpr ⟨⟨_,Nat.lt_succ_self _⟩,first_matches⟩
  have hge : Ladner.index tinyBits + 1 ≤ cutoff sat 0 := by
    obtain ⟨i,hi⟩ := at_cutoff sat 0
    exact Nat.lt_of_le_of_lt (first_index (lt_of_le_of_lt i.isLt through_zero) hi) i.isLt
  have he : Ladner.index tinyBits + 1 = 6434027381 := by decide
  have hm : cutoff sat 0 ≤ cutoff sat 1 := cutoff_mono sat (by decide)
  omega

end Empty

end QGCT.ThirdCut
