module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Counting distinct productive keys at the 492-bit horizon

A key has a surcharge unless it is the unique quiet key for its input
symbol and declared width. This charges repeated entries for a symbol
with different sources while allowing shadowed keys to be ignored.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.Longer

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (limited)
variable {i : ℕ} {d : Desc} {a b e r : Entry}

section Price

def surcharge (k : Key) : ℕ := if quiet k then 0 else 2

def adjusted (r : Entry) : ℕ :=
  base r + if Live r.2 ∧ r.1.work ≠ [] ∧ r.1.input ≠ none then surcharge r.1 else 0

theorem distinct {s : Option ℕ} (ha : takes d s a) (hb : takes d s b) (hne : a.1 ≠ b.1) :
    2 ≤ surcharge a.1 + surcharge b.1 := by
  unfold surcharge
  split_ifs with h₁ h₂ <;> try omega
  obtain ⟨ha₀,ha₁⟩ := h₁
  obtain ⟨hb₀,hb₁⟩ := h₂
  rw [ha.2] at ha₁
  rw [hb.2] at hb₁
  exact (hne ((show ∀ x y : Key, x.state = y.state → x.input = y.input →
      x.work = y.work → x = y by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _
      (ha₀.trans hb₀.symm) (ha.1.2.1.trans hb.1.2.1.symm) (ha₁.trans hb₁.symm))).elim

theorem marked {s : ℕ} (hd : ¬ limited d) (hr : takes d (some s) r) :
    15 + 4*s + moveFee r.2 + surcharge r.1 ≤ adjusted r := by
  rw [adjusted,ite_eq_left ⟨hr.1.2.2,hr.nonempty hd,by rw [hr.1.2.1];simp⟩,←hr.bit hd]

theorem key_bound (w : Bits) :
    price (keyDecoder.decode w) + (if (keyDecoder.decode w).work ≠ [] ∧
      (keyDecoder.decode w).input ≠ none then surcharge (keyDecoder.decode w) else 0)
    ≤ 2*w.length := by
  split
  next h =>
    obtain ⟨hw,hi⟩ := h
    obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp hi
    rw [price,ite_eq_right hw,hn]
    let u := dropDelimited (dropDelimited w)
    have h₁ : 0 < u.length := by
      apply List.length_pos_iff.mpr
      intro he
      change (frames u).map symDecoder.decode ≠ [] at hw
      simp [he] at hw
    have h₂ : 2*(undelimit (dropDelimited w)).length + 1 + u.length ≤
        (dropDelimited w).length := rest_cost _ h₁
    have h₃ := rest_cost w (by omega)
    have h₄ : (undelimit (dropDelimited w)).length = n+1 := sym_size hn
    simp only [surcharge]
    split
    · omega
    next hq =>
      by_cases ht : 2 ≤ u.length ∨ 0 < (undelimit w).length
      · omega
      exfalso
      apply hq
      refine ⟨show (undelimit w).length = 0 from by omega,?_⟩
      change (frames u).map symDecoder.decode =
        List.replicate ((frames u).map symDecoder.decode).length none
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp (show u.length = 1 by omega)
      rw [hx]
      cases x <;> simp only [frames_cons,undelimit,dropDelimited,frames_nil,
        List.map_cons,List.map_nil] <;> rfl
  exact Fourth.key w

end Price

section Lookup

def visible (d : Desc) (s : Option ℕ) (r : Entry) : Prop :=
  takes d s r ∧ locate d r.1 = some r

def moves (d : Desc) (s : ℕ) (r : Entry) : Prop :=
  passes d s r ∧ locate d r.1 = some r

theorem visible.of_fires {c : SCfg} {s : Option ℕ}
    (hr : fires d c s r) (hc : adequate d c) : visible d s r := by
  refine ⟨hr.takes hc,?_⟩
  obtain ⟨q,_,he,_⟩ := hr
  rwa [(locate_spec he).2]

theorem moves.visible {s : ℕ} (ha : moves d s a) : Longer.visible d (some s) a :=
  ⟨ha.1.1,ha.2⟩

theorem visible.ext {s : Option ℕ} (ha : visible d s a) (hb : visible d s b)
    (he : a.1 = b.1) : a = b := by
  exact Option.some.inj <| ha.2.symm.trans ((congrArg (locate d) he).trans hb.2)

open QGCT.Transit (observed) in
lemma lookup_crossing {s t : ℕ} {c : SCfg} {o : List ℕ}
    (hc : adequate d c) (hp : c.inputPos ≤ 2)
    (hy : observed d [1,s,1,0] t c o) (hn : ¬observed d [1,s,0,0] t c o) :
    ∃ r, moves d s r := by
  induction t generalizing c o with
  | zero => exact (hn hy).elim
  | succ t ih =>
    let j := inputSymbol [1,s,1,0] c.inputPos
    have h₁ : inputSymbol [1,s,1,0] c.inputPos = j := rfl
    have h₂ : inputSymbol [1,s,0,0] c.inputPos = j := by
      unfold j
      generalize c.inputPos = p at *
      interval_cases p <;> rfl
    obtain ⟨r,hr⟩ : ∃ r, fires d c j r := by
      by_contra he
      exact hn ((Fourth.silent he h₂).mpr ((Fourth.silent he h₁).mp hy))
    have hy' := (hr.next h₁).mp hy
    have hn' := mt (hr.next h₂).mpr hn
    have hc' := correct_width hc j r
    by_cases he : (runAct c j r).inputPos ≤ 2
    · exact ih hc' he hy' hn'
    have hm : r.2.inputTape = .pos ∧ c.inputPos = 2 := by
      simp only [runAct] at he
      cases h : r.2.inputTape <;> rw [h] at he <;> simp only [moveInput] at he <;>
        (try split at he) <;> first | omega | exact ⟨rfl,by omega⟩
    have hs : r.2.state ≠ none := by
      intro h
      have hs : (runAct c j r).state = none := h
      apply hn'
      rw [observed,Function.iterate_fixed (stepOut_of_state_eq_none hs _) t] at hy' ⊢
      exact hy'
    have hv := visible.of_fires hr hc
    have hj : j = some s := by unfold j;rw [hm.2];rfl
    rw [hj] at hv
    exact ⟨r,⟨hv.1,hm.1,hs⟩,hv.2⟩

theorem crossed (h : Matches sat 4 i) (s : Bool) :
    ∃ z, passes (descAt i) (eBit s) z ∧ locate (descAt i) z.1 = some z := by
  obtain ⟨hy,hn⟩ := First.through_four h s
  exact lookup_crossing (s:=eBit s) (t:=Ladner.clock i 4) (o:=[])
    (complete (descAt i)) (show 1 ≤ 2 by decide) hy hn

end Lookup

section Budget

def adjustedBill (r : Entry) := adjusted r + additions r.2

def adjustedToll (d : Desc) := ∑ r ∈ d.table.toFinset, adjusted r

lemma adjusted_item (w : Bits) : adjustedBill (row w) ≤ w.length := by
  let k := keyDecoder.decode (undelimit w)
  let a := actDecoder.decode (dropDelimited w)
  change adjustedBill (k,a) ≤ w.length
  have hk : price k + (if k.work ≠ [] ∧ k.input ≠ none then surcharge k else 0)
      ≤ 2*(undelimit w).length := key_bound _
  by_cases h : Live a
  · have ha : 4 + moveFee a + additions a ≤ (dropDelimited w).length := Fourth.active _ h
    have := rest_cost w (by omega)
    simp only [adjustedBill,adjusted,base,h,true_and,↓reduceIte]
    omega
  have ha : additions a ≤ (dropDelimited w).length := Fourth.inactive _ h
  simpa [adjustedBill,adjusted,base,h] using ha.trans (Turing.MultiTapeTM.length_dropDelimited_le _)

lemma adjusted_all (w : Bits) (ht : 0 < (decodeDesc (undelimit w)).tapes)
    (hr : 4 ≤ (decodeDesc (undelimit w)).table.length) :
    4*(∑ r ∈ (decodeDesc (undelimit w)).table.toFinset, adjustedBill r) + 14 ≤ w.length := by
  let y := dropDelimited (dropDelimited (undelimit w))
  have hh : (decodeDesc (undelimit w)).table = (frames y).map row := rfl
  have hs := Fourth.list_sum adjustedBill (decodeDesc (undelimit w)).table
  rw [hh,List.map_map] at hs
  have he : ((frames y).map (adjustedBill ∘ row)).sum ≤ ((frames y).map List.length).sum :=
    List.sum_le_sum fun z _ => adjusted_item z
  rw [hh]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hs.trans he)) _).trans (headers w ht hr)

lemma adjusted_heavy {x : List ℕ} {t : ℕ} (ha : Accepts d x t) (hd : ¬limited d) :
    adjustedToll d + 34 ≤ ∑ r ∈ d.table.toFinset, adjustedBill r := by
  have hh := Fourth.heavy ha hd
  simp only [Fourth.chargeRow,Fourth.toll,adjustedBill,adjustedToll,sum_add_distrib] at *
  omega

set_option exponentiation.threshold 500

theorem adjusted_limit (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (hr : 4 ≤ (descAt i).table.length) (h : Matches sat 4 i) :
    adjustedToll (descAt i) ≤ 85 := by
  have hw : (Ladner.word i).length ≤ 492 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have ht : 0 < (descAt i).tapes := Nat.pos_of_ne_zero fun he => hd (.inl he)
  have h₁ : 4*(∑ r ∈ (descAt i).table.toFinset, adjustedBill r) + 14 ≤ (Ladner.word i).length :=
    adjusted_all _ ht hr
  have h₂ := adjusted_heavy ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes) hd
  omega

theorem toll_limit (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (hr : 4 ≤ (descAt i).table.length) (h : Matches sat 4 i) : toll (descAt i) ≤ 85 :=
  le_trans (sum_le_sum fun _ _ => Nat.le_add_right _ _) (adjusted_limit hi hd hr h)

end Budget

section Counting

def budgeted (d : Desc) := 4 ≤ d.table.length → adjustedToll d ≤ 85

lemma five_adjusted {x y z : Entry} (hs : budgeted d)
    (ha : a ∈ d.table) (hb : b ∈ d.table) (hz : z ∈ d.table)
    (hx : x ∈ d.table) (hy : y ∈ d.table)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (hxa : x ≠ a) (hxb : x ≠ b)
    (hxz : x ≠ z) (hya : y ≠ a) (hyb : y ≠ b) (hyz : y ≠ z) (hyx : y ≠ x) :
    adjusted a + adjusted b + adjusted z + adjusted x + adjusted y ≤ 85 := by
  have hl : ({y,x,a,b,z} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,ha,hb,hz,hx,hy]
  have hc := (card_le_card hl).trans (List.toFinset_card_le _)
  have ht := sum_le_sum_of_subset (f:=adjusted) hl
  simp [hab,haz,hbz,hxa,hxb,hxz,hya,hyb,hyz,hyx] at ht hc
  change _ ≤ adjustedToll d at ht
  have := hs (by omega)
  omega

lemma blank_adjusted (hd : ¬limited d) (ha : takes d none a) : 11 ≤ adjusted a :=
  le_trans (ha.blank hd).1 (Nat.le_add_right _ _)

lemma moving_adjusted {s : ℕ} (hd : ¬limited d) (ha : passes d s a) :
    17 + 4*s + surcharge a.1 ≤ adjusted a := by
  have hh := marked hd ha.1
  rw [moveFee,ite_eq_left ha.2.1] at hh
  omega

/-- Even counting shadowed live entries, there cannot be a third one row
distinct as a key-action pair. -/
theorem no_third_one {x y z : Entry} (hd : ¬limited d) (hs : budgeted d)
    (ha : takes d none a) (hb : passes d 0 b) (hz : passes d 1 z)
    (hx : takes d (some 1) x) (hy : takes d (some 1) y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hyx : y ≠ x) : False := by
  have hi := five_adjusted hs ha.1.1 hb.1.1.1 hz.1.1.1 hx.1.1 hy.1.1
    (ha.ne hb.1 (by decide)) (ha.ne hz.1 (by decide)) (hb.1.ne hz.1 (by decide))
    (hx.ne ha (by decide)) (hx.ne hb.1 (by decide)) hxz
    (hy.ne ha (by decide)) (hy.ne hb.1 (by decide)) hyz hyx
  have ca := blank_adjusted hd ha
  have cb := moving_adjusted hd hb
  have cz := moving_adjusted hd hz
  have cx := marked hd hx
  have cy := marked hd hy
  omega

/-- Two distinct productive one keys and two distinct productive zero
keys would require at least 87 undoubled units from a budget of 85. -/
theorem no_two_pairs {x y z : Entry} (hd : ¬limited d) (hs : budgeted d)
    (ha : takes d none a) (hb : passes d 0 b) (hz : passes d 1 z)
    (hx : takes d (some 1) x) (hy : takes d (some 0) y)
    (hxz : x.1 ≠ z.1) (hyb : y.1 ≠ b.1) : False := by
  have hi := five_adjusted hs ha.1.1 hb.1.1.1 hz.1.1.1 hx.1.1 hy.1.1
    (ha.ne hb.1 (by decide)) (ha.ne hz.1 (by decide)) (hb.1.ne hz.1 (by decide))
    (hx.ne ha (by decide)) (hx.ne hb.1 (by decide)) (fun h => hxz (congrArg Prod.fst h))
    (hy.ne ha (by decide)) (fun h => hyb (congrArg Prod.fst h)) (hy.ne hz.1 (by decide))
    (hy.ne hx (by decide))
  have ca := blank_adjusted hd ha
  have cb := moving_adjusted hd hb
  have cz := moving_adjusted hd hz
  have cx := marked hd hx
  have cy := marked hd hy
  have c₁ := distinct hx hz.1 hxz
  have c₀ := distinct hy hb.1 hyb
  omega

end Counting

set_option exponentiation.threshold 500

/-- All productive rows at the declared width are covered, including
shadowed entries. The actual first matches on the required right moves
are supplied explicitly. -/
theorem split_rows (hi : i+1 < 2^493) (hd : ¬limited (descAt i)) (h : Matches sat 4 i) :
    let d := descAt i
    (∃ z, passes d 1 z ∧ locate d z.1 = some z ∧
      ∀ r, takes d (some 1) r → r.1 = z.1) ∨
    ∃ z x b, passes d 1 z ∧ locate d z.1 = some z ∧
      takes d (some 1) x ∧ x.1 ≠ z.1 ∧ passes d 0 b ∧ locate d b.1 = some b ∧
      (∀ r, takes d (some 1) r → r = z ∨ r = x) ∧
      (∀ r, takes d (some 0) r → r.1 = b.1) := by
  let d := descAt i
  have hs : budgeted d := fun hr => adjusted_limit hi hd hr h
  have hnil : Accepts d [] (Ladner.clock i 0) := (matched h (w:=[]) (by simp)).mpr nil_yes
  obtain ⟨a,ha⟩ := initial hnil
  have ha' : takes d none a := ha.takes (complete d)
  obtain ⟨z,hz,hl⟩ : ∃ z, passes d 1 z ∧ locate d z.1 = some z := crossed h true
  obtain ⟨b,hb,hk⟩ : ∃ b, passes d 0 b ∧ locate d b.1 = some b := crossed h false
  by_cases hu : ∀ r, takes d (some 1) r → r.1 = z.1
  · exact .inl ⟨z,hz,hl,hu⟩
  push Not at hu
  obtain ⟨x,hx,hxz⟩ := hu
  refine .inr ⟨z,x,b,hz,hl,hx,hxz,hb,hk,?_,?_⟩
  · intro r hr
    by_contra! hn
    exact no_third_one hd hs ha' hb hz hx hr (fun he => hxz (congrArg Prod.fst he))
      hn.1 hn.2
  intro r hr
  by_contra hn
  exact no_two_pairs hd hs ha' hb hz hx hr hxz hn

theorem split (hi : i+1 < 2^493) (hd : ¬limited (descAt i)) (h : Matches sat 4 i) :
    let d := descAt i
    (∃ z, passes d 1 z ∧ locate d z.1 = some z ∧
      ∀ r, takes d (some 1) r → r.1 = z.1) ∨
    ∃ z x b, passes d 1 z ∧ locate d z.1 = some z ∧
      takes d (some 1) x ∧ x.1 ≠ z.1 ∧ passes d 0 b ∧ locate d b.1 = some b ∧
      (∀ r, takes d (some 1) r → r.1 = z.1 ∨ r.1 = x.1) ∧
      (∀ r, takes d (some 0) r → r.1 = b.1) := by
  rcases split_rows hi hd h with hz|⟨z,x,b,hz,hl,hx,hne,hb,hk,hu,hv⟩
  · exact .inl hz
  refine .inr ⟨z,x,b,hz,hl,hx,hne,hb,hk,?_,hv⟩
  intro r hr
  exact (hu r hr).imp (congrArg Prod.fst) (congrArg Prod.fst)

/-- Restricting to first matches gives statement-level equality of rows,
so a lookup cannot select a conflicting shadowed action. -/
theorem split_visible (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (h : Matches sat 4 i) :
    let d := descAt i
    (∃ z, moves d 1 z ∧ ∀ r, visible d (some 1) r → r=z) ∨
    ∃ z x b, moves d 1 z ∧ visible d (some 1) x ∧ x ≠ z ∧ moves d 0 b ∧
      (∀ r, visible d (some 1) r → r=z ∨ r=x) ∧
      (∀ r, visible d (some 0) r → r=b) := by
  let d := descAt i
  rcases Longer.split hi hd h with ⟨z,hz,hl,hu⟩|⟨z,x,b,hz,hl,hx,hne,hb,hk,hu,hv⟩
  · exact .inl ⟨z,⟨hz,hl⟩,fun r hr => hr.ext ⟨hz.1,hl⟩ (hu r hr.1)⟩
  have mz : moves d 1 z := ⟨hz,hl⟩
  have mb : moves d 0 b := ⟨hb,hk⟩
  by_cases he : ∀ r, visible d (some 1) r → r=z
  · exact .inl ⟨z,mz,he⟩
  push Not at he
  obtain ⟨y,hy,hyz⟩ := he
  have he' : y.1 = x.1 :=
    (hu y hy.1).resolve_left (fun he => hyz (hy.ext mz.visible he))
  refine .inr ⟨z,y,b,mz,hy,hyz,mb,?_,fun r hr => hr.ext mb.visible (hv r hr.1)⟩
  intro r hr
  rcases hu r hr.1 with he|he
  · exact .inl (hr.ext mz.visible he)
  exact .inr (hr.ext hy (he.trans he'.symm))

/-- The second alternative can be oriented with the actual response on
the initial one. The other key may be shadowed, but every selected
one-response belongs to this pair. -/
theorem split_initial (hi : i+1 < 2^493) (hd : ¬limited (descAt i))
    (h : Matches sat 4 i) :
    let d := descAt i
    (∃ z, passes d 1 z ∧ locate d z.1 = some z ∧
      ∀ r, takes d (some 1) r → r.1 = z.1) ∨
    ∃ a e u, fires d (init d) (some 1) a ∧ takes d (some 1) e ∧ e.1 ≠ a.1 ∧
      moves d 0 u ∧ (∀ r, visible d (some 1) r → r=a ∨ r=e) ∧
      (∀ r, visible d (some 0) r → r=u) ∧
      (a.2.inputTape ≠ .pos → e.2.inputTape = .pos) := by
  let d := descAt i
  rcases split_rows hi hd h with hz|⟨z,x,b,hz,hl,hx,hne,hb,hk,ht,hv⟩
  · exact .inl hz
  have mb : moves d 0 b := ⟨hb,hk⟩
  have hub : ∀ r, visible d (some 0) r → r=b :=
    fun r hr => hr.ext mb.visible (hv r hr.1)
  obtain ⟨a,ha⟩ := initial (First.through_four h true).1
  change fires d (init d) (some 1) a at ha
  rcases ht _ (ha.takes (complete d)) with h'|h'
  · rw [h'] at ha
    exact .inr ⟨z,x,b,ha,hx,hne,mb,fun r hr => ht r hr.1,hub,
      fun hn => (hn hz.2.1).elim⟩
  rw [h'] at ha
  exact .inr ⟨x,z,b,ha,hz.1,hne.symm,mb,fun r hr => (ht r hr.1).symm,hub,fun _ => hz.2.1⟩

end QGCT.Longer
