module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Distinct source costs with compulsory SAT transitions

A source omits the input symbol and the action. This lets us charge a
common source cost once and keep the input and action cost on every
compulsory row. A repeated source pays its full cost a second time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.FinerPool

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (Source origin pool)
variable {i : ℕ} {d : Desc} {a b e r : Entry}

def workCost : List (Option ℕ) → ℕ
  | [] => 0
  | [none] => 6
  | [none,none] | [some 0] => 8
  | [none,none,none] | [none,some 0] => 10
  | _ => 12

lemma work_le (w : Bits) :
    workCost ((frames w).map symDecoder.decode) ≤ 4 + 2*w.length := by
  by_cases hl : 4 ≤ w.length
  · exact le_trans (show workCost ((frames w).map symDecoder.decode) ≤ 12 by
      unfold workCost; split <;> decide) (by omega)
  match w with
  | [] => simp [workCost]
  | [a] => cases a <;> simp only [frames_cons,undelimit,dropDelimited,frames_nil,
        List.map_cons,List.map_nil] <;> decide
  | [a,b] => cases a <;> cases b <;> simp only [frames_cons,undelimit,dropDelimited,frames_nil,
        List.map_cons,List.map_nil] <;> decide
  | [a,b,c] => cases a <;> cases b <;> cases c <;>
      simp only [frames_cons,undelimit,dropDelimited,frames_nil,List.map_cons,List.map_nil] <;> decide
  | _::_::_::_::_ => simp at hl

def sourceCost (s : Source) := 4*s.1 + workCost s.2

/-- Price of the framed source, in units of two outer bits. -/
def value (s : Source) := 2 * sourceCost s + 1

def cheapSet : Finset Source :=
  {(0,[]),(1,[]),(2,[]),(0,[none]),(1,[none]),(0,[none,none]),(0,[some 0]),
   (0,[none,none,none]),(0,[none,some 0])}

lemma cheap_mem (s : Source) (h : sourceCost s < 12) : s ∈ cheapSet := by
  rcases s with ⟨q,u⟩
  change 4*q + workCost u < 12 at h
  have hq : q ≤ 2 := by omega
  interval_cases q <;> unfold workCost at h <;> split at h <;>
    first | omega | simp [cheapSet]

def rebate (p : ℕ) := ∑ s ∈ cheapSet, (p - sourceCost s)

lemma rebate_ten : rebate 10 = 26 := by norm_num [rebate,cheapSet,sourceCost,workCost]
lemma rebate_twelve : rebate 12 = 44 := by norm_num [rebate,cheapSet,sourceCost,workCost]

lemma priced (S : Finset Source) {p : ℕ} (hp : p ≤ 12) :
    (2*p+1)*S.card ≤ (∑ s ∈ S, value s) + 2*rebate p := by
  have hr : ∑ s ∈ S, (p - sourceCost s) ≤ rebate p := by
    rw [←sum_subset (inter_subset_left (s₁:=S) (s₂:=cheapSet)) (by
      intro s hs hn
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hh =>
        hn (mem_inter.mpr ⟨hs,cheap_mem s (hh.trans_le hp)⟩)))]
    unfold rebate
    exact sum_le_sum_of_subset inter_subset_right
  have h := sum_le_sum (s:=S) (f:=fun _ => 2*p+1)
    (g:=fun s => value s + 2*(p - sourceCost s)) (fun s _ => by unfold value; omega)
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,←mul_sum] at h
  omega

def symbolCost (q : Option ℕ) (v : List (Option ℕ)) : ℕ :=
  match q with
  | none => 0
  | some j => 4+4*j + if v = [] then 2 else 0

def keyCost (k : Key) := symbolCost k.input k.work

lemma key_charge (w : Bits) :
    sourceCost ((keyDecoder.decode w).state,(keyDecoder.decode w).work) +
      keyCost (keyDecoder.decode w) ≤ 2*w.length := by
  let u := dropDelimited (dropDelimited w)
  let v := (frames u).map symDecoder.decode
  let z := undelimit (dropDelimited w)
  change 4*(undelimit w).length + workCost v + symbolCost (symDecoder.decode z) v ≤ _
  have hl : 2*z.length + u.length ≤ (dropDelimited w).length :=
    length_undelimit_add_dropDelimited_le _
  have hl' := length_undelimit_add_dropDelimited_le w
  by_cases hv : v = []
  · rw [hv,workCost]
    cases hs : symDecoder.decode z with
    | none => rw [symbolCost]; omega
    | some j =>
      have := sym_size hs
      have := rest_cost w (by omega)
      rw [symbolCost,ite_eq_left rfl]
      omega
  have hu : 0 < u.length := by
    apply List.length_pos_iff.mpr
    intro he
    simp [v,he] at hv
  have hw : workCost v ≤ 4 + 2*u.length := work_le u
  have hl₁ : 2*z.length + 1 + u.length ≤ (dropDelimited w).length := rest_cost _ hu
  have hl₂ := rest_cost w (by omega)
  cases hs : symDecoder.decode z with
  | none => rw [symbolCost]; omega
  | some j =>
    have := sym_size hs
    rw [symbolCost,ite_eq_right hv]
    omega

def premium (r : Entry) : ℕ :=
  if Live r.2 then 5 + moveFee r.2 + keyCost r.1 else 0

def unchanged (a : Act) := ∀ ts, applyTapes ts a.workTapes = ts

def device (a : Act) := max (4*total a) (if unchanged a then 0 else 8)

def tax (r : Entry) :=
  if Live r.2 then device r.2 + (if r.2.inputTape = .neg then 2 else 0) else 4*total r.2

lemma device_bound (w : Bits) :
    device (actDecoder.decode w) ≤ 2*(undelimit (dropDelimited w)).length := by
  refine max_le (by have := inside_total w; omega) ?_
  let u := undelimit (dropDelimited w)
  have hh (h : u.length ≤ 3) : unchanged (actDecoder.decode w) := by
    change ∀ ts, applyTapes ts ((frames u).map tapeActDecoder.decode) = ts
    have inert (l : List Bits) (hl : ∀ x ∈ l, x.length ≤ 1) :
        ∀ ts, applyTapes ts (l.map tapeActDecoder.decode) = ts := by
      induction l with
      | nil => intro ts; cases ts <;> rfl
      | cons x l ih =>
        have hx := hl x (by simp)
        have he : tapeActDecoder.decode x = (none,.zero) := by
          match x with
          | [] => rfl
          | [b] => cases b <;> rfl
          | _::_::_ => simp at hx
        intro ts
        cases ts with
        | nil => rfl
        | cons t ts =>
          rw [List.map_cons,applyTapes,he,ih (by intro x hx;exact hl x (by simp [hx]))]
          rfl
    apply inert
    intro x hx
    have ht := List.le_sum_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩ :
      x.length ∈ (frames u).map List.length)
    have := sizes u
    omega
  by_cases h : u.length ≤ 3
  · rw [ite_eq_left (hh h)]; omega
  change _ ≤ 2 * u.length
  split <;> omega

lemma active_bound (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + moveFee (actDecoder.decode w) + extra (actDecoder.decode w) +
      device (actDecoder.decode w) + (if (actDecoder.decode w).inputTape = .neg then 2 else 0)
      ≤ w.length := by
  have h1 := suffix w h
  have h2 := rest_cost (dropDelimited w) (by omega)
  have h3 := rest_cost w (by omega)
  have h4 := device_bound w
  rw [moveFee]
  by_cases hb : undelimit w = []
  · have h0 : (actDecoder.decode w).inputTape = .zero := by
      change signDecoder.decode (undelimit w) = .zero
      rw [hb]; rfl
    rw [h0]
    simp only [reduceCtorEq,↓reduceIte]
    omega
  have := List.length_pos_iff.mpr hb
  split_ifs <;> first | omega | (exfalso; grind)

def bill (r : Entry) := value (origin r) + 2*(premium r + extra r.2 + tax r)

lemma row_bound (w : Bits) : bill (row w) ≤ 2*w.length+1 := by
  have hk : sourceCost (origin (row w)) + keyCost (row w).1 ≤ 2*(undelimit w).length :=
    key_charge _
  unfold bill value premium tax
  split
  next h =>
    have ha : 4 + moveFee (row w).2 + extra (row w).2 + device (row w).2 +
        (if (row w).2.inputTape = .neg then 2 else 0) ≤ (dropDelimited w).length :=
      active_bound _ h
    have := rest_cost w (by omega)
    omega
  next hn =>
    have ha : additions (row w).2 ≤ (dropDelimited w).length := Fourth.inactive _ hn
    unfold additions at ha
    have hx : extra (row w).2 = 0 := by
      rw [extra,ite_eq_right (by intro he; exact hn (.inr (by rw [he];simp)))]
    have := length_undelimit_add_dropDelimited_le w
    omega

lemma row_list (l : List Bits) :
    ∑ r ∈ (l.map row).toFinset, bill r ≤ 2*(l.map List.length).sum + l.length := by
  refine (list_sum bill _).trans ?_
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
      2*(∑ r ∈ d.table.toFinset, bill r) + 2 + 4*d.tapes + 4*d.q₀ ≤ w.length := by
  let v := undelimit w
  let u := dropDelimited (dropDelimited v)
  change (frames u).map row ≠ [] →
    2*(∑ r ∈ ((frames u).map row).toFinset, bill r) + 2 +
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

def distinctSpend (d : Desc) := ∑ s ∈ pool d, value s

def repeatedSpend (d : Desc) := ∑ r ∈ d.table.toFinset, value (origin r)

def liveSpend (d : Desc) := ∑ r ∈ d.table.toFinset, premium r

def fees (d : Desc) := ∑ r ∈ d.table.toFinset, tax r

lemma aggregate_spend (i : ℕ)
    (h : Matches sat 4 i) :
    let d := descAt i
    2*(repeatedSpend d + 2*(liveSpend d + 2 + fees d)) + 2 + 4*d.tapes + 4*d.q₀ ≤
      (Ladner.word i).length := by
  have hnil := (matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes
  obtain ⟨r,hr,ho⟩ := occurs hnil
  have he : 2 ≤ ∑ r ∈ (descAt i).table.toFinset, extra r.2 := by
    have hh := single_le_sum (f:=fun r : Entry => extra r.2) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hr)
    rwa [extra,ite_eq_left ho] at hh
  have hw := gross (Ladner.word i) (List.ne_nil_of_mem hr)
  change 2*(∑ r ∈ (descAt i).table.toFinset, bill r) + 2 + 4*(descAt i).tapes +
    4*(descAt i).q₀ ≤ (Ladner.word i).length at hw
  simp only [bill,sum_add_distrib,←mul_sum] at hw
  dsimp only [repeatedSpend,liveSpend,fees]
  omega

lemma discard_duplicate {T : Finset Entry} (hb : b ∈ T) (hne : a ≠ b)
    (he : origin a = origin b) : (T.erase a).image origin = T.image origin := by
  refine Subset.antisymm (image_mono origin (erase_subset _ _)) ?_
  intro s hs
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
  by_cases ha : r = a
  · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hne.symm,hb⟩,by rw [ha,he]⟩
  exact mem_image.mpr ⟨r,mem_erase.mpr ⟨ha,hr⟩,rfl⟩

lemma duplicate {T : Finset Entry} (ha : a ∈ T) (hb : b ∈ T)
    (hne : a ≠ b) (he : origin a = origin b) :
    (∑ s ∈ T.image origin, value s) + value (origin a) ≤ ∑ r ∈ T, value (origin r) := by
  rw [←sum_erase_add T _ ha,←discard_duplicate hb hne he]
  exact Nat.add_le_add_right (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) _

lemma coincident {x y : Option ℕ} {u : SCfg}
    (ha : fires d u x a) (hb : fires d u y b) : origin a = origin b := by
  obtain ⟨q,hq,he,_⟩ := ha
  obtain ⟨p,hp,hf,_⟩ := hb
  rw [origin,origin,(locate_spec he).2,(locate_spec hf).2,Option.some.inj (hq.symm.trans hp)]

def tapeBonus (d : Desc) : ℕ := if d.tapes = 0 then 2 else 0

lemma blank_fee (ha : takes d none a) : 5 ≤ premium a := by
  rw [premium,ite_eq_left ha.1.2.2]
  omega

lemma live_bit {n : ℕ} (ha : takes d (some n) a) :
    premium a = 9 + 4*n + tapeBonus d + moveFee a.2 := by
  have hw : a.1.work = [] ↔ d.tapes = 0 := by rw [←ha.2,List.length_eq_zero_iff]
  rw [premium,ite_eq_left ha.1.2.2,keyCost,ha.1.2.1,symbolCost,tapeBonus]
  simp only [hw]
  omega

lemma live_move {n : ℕ} (ha : passes d n a) :
    premium a = 11 + 4*n + tapeBonus d := by
  rw [live_bit ha.1,moveFee,ite_eq_left ha.2.1]
  omega

lemma four_spend {z : Entry} (ha : a ∈ d.table) (hb : b ∈ d.table) (hz : z ∈ d.table)
    (he : e ∈ d.table) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hea : e ≠ a) (heb : e ≠ b) (hez : e ≠ z) :
    premium a + premium b + premium z + premium e ≤ liveSpend d := by
  have hl : ({e,a,b,z} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,ha,hb,hz,he]
  rw [add_comm]
  simpa [hab,haz,hbz,hea,heb,hez,liveSpend,add_assoc] using
    (sum_le_sum_of_subset (f:=premium) hl)

open QGCT.Transit (observed)

def inert (d : Desc) (a : Act) := d.tapes = 0 ∨ unchanged a

lemma inert.apply (hi : inert d r.2) {c : SCfg} (hc : adequate d c) :
    applyTapes c.workTapes r.2.workTapes = c.workTapes := by
  rcases hi with h|h
  · rw [List.length_eq_zero_iff.mp ((show c.workTapes.length = d.tapes from hc).trans h)]
    rfl
  exact h _

def forward (d : Desc) := ∀ r, takes d (some 1) r →
  r.2.inputTape ≠ .neg ∧ inert d r.2

def offset (c : SCfg) := {c with inputPos := c.inputPos + 1}

lemma offset_fires (c : SCfg) (b : Option ℕ) :
    fires d (offset c) b r ↔ fires d c b r := Iff.rfl

lemma shift_suffix {c : SCfg} {n : ℕ} (hn : 1 ≤ n) (x y o : List ℕ) (t : ℕ)
    (hx : ∀ p ≥ n, inputSymbol y (p+1) = inputSymbol x p)
    (hf : ∀ r, takes d (inputSymbol x n) r → r.2.inputTape ≠ .neg)
    (hc : adequate d c) (hp : n ≤ c.inputPos) :
    observed d x t c o ↔ observed d y t (offset c) o := by
  induction t generalizing c o with
  | zero => rfl
  | succ t ih =>
    let b := inputSymbol x c.inputPos
    have hb : inputSymbol y (offset c).inputPos = b := hx c.inputPos hp
    by_cases he : ∃ r, fires d c b r
    · obtain ⟨r,hr⟩ := he
      have hm : c.inputPos = n → r.2.inputTape ≠ .neg := by
        intro h
        have : b = inputSymbol x n := by unfold b; rw [h]
        exact hf r (this ▸ hr.takes hc)
      have ha : n ≤ (runAct c b r).inputPos := by
        simp only [runAct]
        cases h : r.2.inputTape with
        | zero => exact hp
        | neg_one =>
          have := mt hm (not_not.mpr h)
          simp only [moveInput]; omega
        | one => simp only [moveInput]; split <;> omega
      have he' : runAct (offset c) b r = offset (runAct c b r) := by
        have hx : moveInput (c.inputPos + 1) b r.2.inputTape =
            moveInput c.inputPos b r.2.inputTape + 1 := by
          cases r.2.inputTape <;> simp [moveInput,Nat.ne_of_gt (hn.trans hp)] <;> (try split) <;> omega
        simp only [runAct,offset,hx]
      rw [hr.next (show inputSymbol x c.inputPos = b from rfl),
        ((offset_fires c b).mpr hr).next hb,he']
      exact ih _ (correct_width hc _ _) ha
    have he' : ¬∃ r, fires d (offset c) b r := he
    rw [Fourth.silent he (show inputSymbol x c.inputPos = b from rfl),Fourth.silent he' hb]

/-- After inserting an extra initial one, shifting the head by one preserves
the computation on a suffix beginning with one. A productive row cannot
cross the left boundary of this suffix. -/
lemma shift {c : SCfg} (hf : forward d) (y o : List ℕ) (t : ℕ)
    (hc : adequate d c) (hp : 1 ≤ c.inputPos) :
    observed d (1::y) t c o ↔ observed d (1::1::y) t (offset c) o := by
  apply shift_suffix (n:=1) (by decide) _ _ _ _ _ _ hc hp
  · intro p hp
    cases p with
    | zero => omega
    | succ => rfl
  exact fun r hr => (hf r hr).1

lemma later {x o : List ℕ} {c : SCfg} {t u : ℕ} (ht : t ≤ u)
    (h : observed d x t c o) : observed d x u c o := by
  have hs : ((stepOut d x)^[t] (c,o)).1.state = none :=
    Option.isNone_iff_eq_none.mp (congrArg Prod.snd h)
  obtain ⟨n,rfl⟩ : ∃ n, u = n+t := ⟨u-t,by omega⟩
  rw [observed,Function.iterate_add_apply,Function.iterate_fixed (stepOut_of_state_eq_none hs _) n]
  exact h

def varied (d : Desc) (t : ℕ) (c : SCfg) (o : List ℕ) :=
  ∀ s : Bool, observed d [1,eBit s,1,0] t c o ∧ ¬ observed d [1,eBit s,0,0] t c o

lemma varied.pos {c : SCfg} {o : List ℕ} {t : ℕ} (hv : varied d t c o) : 0 < t := by
  cases t with
  | zero => exact ((hv false).2 (hv false).1).elim
  | succ => omega

lemma varied.fires {c : SCfg} {o : List ℕ} {t : ℕ} (hv : varied d t c o)
    (s : Bool) {b : Option ℕ} (hy : inputSymbol [1,eBit s,1,0] c.inputPos = b)
    (hn : inputSymbol [1,eBit s,0,0] c.inputPos = b) : ∃ a, Fourth.fires d c b a := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.pos.ne'
  by_contra he
  exact (hv s).2 ((Fourth.silent he hn).mpr ((Fourth.silent he hy).mp (hv s).1))

def block (d : Desc) (c u : SCfg) (n : ℕ) (v : List ℕ) :=
  ∀ (y w : List ℕ) (k : ℕ), observed d (1::y) (k+n) c w ↔
    observed d (1::y) k u (w++v)

lemma first_pass (hf : forward d) {c : SCfg} {o : List ℕ} {t : ℕ}
    (hp : c.inputPos = 1) (hc : adequate d c) (hv : varied d t c o) :
    ∃ (u : SCfg) (n m : ℕ) (v : List ℕ),
      u.inputPos = 2 ∧ u.workTapes = c.workTapes ∧ t = m+n ∧
      varied d m u (o++v) ∧ block d c u n v := by
  induction t generalizing c o with
  | zero => exact (Nat.lt_irrefl _ hv.pos).elim
  | succ t ih =>
    obtain ⟨e,he⟩ := hv.fires false (b:=some 1) (by rw [hp];rfl) (by rw [hp];rfl)
    obtain ⟨hm,hw⟩ := hf e (he.takes hc)
    let u := runAct c (some 1) e
    let v := e.2.output.toList
    have hu : u.workTapes = c.workTapes := inert.apply (r:=e) hw hc
    have hn : block d c u 1 v := by
      intro y w k
      exact he.next (by rw [hp];rfl : inputSymbol (1::y) c.inputPos = some 1)
    have hv' : varied d t u (o++v) := by
      intro s
      exact ⟨(hn _ o t).mp (hv s).1,mt (hn _ o t).mpr (hv s).2⟩
    have hx : u.inputPos = 2 ∨ u.inputPos = 1 := by
      change moveInput c.inputPos (some 1) e.2.inputTape = 2 ∨
        moveInput c.inputPos (some 1) e.2.inputTape = 1
      rw [hp]
      cases h : e.2.inputTape
      · exact .inr rfl
      · exact (hm h).elim
      · exact .inl rfl
    rcases hx with hx|hx
    · exact ⟨u,1,t,v,hx,hu,rfl,hv',hn⟩
    obtain ⟨z,n,m,w,hz,hu',ht,hv'',hb⟩ := ih hx (correct_width hc (some 1) e) hv'
    refine ⟨z,n+1,m,v++w,hz,hu'.trans hu,by omega,by rwa [←List.append_assoc],?_⟩
    intro y f k
    rw [←Nat.add_assoc,hn _ _ (k+n),hb, List.append_assoc]


lemma clocks (h : Matches sat 4 i) : 2*Ladner.clock i 3 ≤ Ladner.clock i 4 := by
  have hi : 4 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  obtain ⟨m,rfl⟩ : ∃ m, i = m + 4 := ⟨i-4,by omega⟩
  change 2*8^(m+4) ≤ 10^(m+4)
  rw [pow_add,pow_add]
  have := Nat.pow_le_pow_left (by decide : 8 ≤ 10) m
  omega

/-- Resetting on the leading one would imply that [1,1,0,0] accepts.
The three-bit acceptance bounds the duration of the first block. The
two-bit acceptance prevents any output in that block. -/
lemma cannot_reset (h : Matches sat 4 i) (hf : forward (descAt i)) {n : ℕ} {v : List ℕ}
    (hb : block (descAt i) (init (descAt i)) (offset (init (descAt i))) n v) : False := by
  let d := descAt i
  change block d (init d) (offset (init d)) n v at hb
  have h₂ : observed d [1,1] (Ladner.clock i 2) (init d) [] :=
    (matched h (w:=[true,true]) (by decide)).mpr (pair_yes _)
  have h₃ : observed d [1,0,0] (Ladner.clock i 3) (init d) [] :=
    (matched h (w:=[true,false,false]) (by decide)).mpr (three _ _)
  have h₄ : ¬ observed d [1,1,0,0] (Ladner.clock i 4) (init d) [] :=
    (First.through_four h true).2
  have hn : n < Ladner.clock i 3 := by
    by_contra! ht
    have hh := (hb [0,0] [] 0).mp (by rw [zero_add]; exact later ht h₃)
    have : (some d.q₀).isNone = true := congrArg Prod.snd hh
    contradiction
  have hv : v = [] := by
    have h₁ := (hb [1] [] (Ladner.clock i 2+n)).mp (later (by omega) h₂)
    have h₀ := (shift hf [] ([]++v) (Ladner.clock i 2+n) (complete d) (by rfl)).mpr h₁
    have hl := limit ((hb [] ([]++v) (Ladner.clock i 2)).mp h₀)
    simp only [List.length_append,List.length_nil] at hl
    exact List.length_eq_zero_iff.mp (by omega)
  apply h₄
  have hc := clocks h
  apply later (t:=Ladner.clock i 3+n) (by omega)
  apply (hb _ _ _).mpr
  rw [hv]
  exact (shift hf [0,0] [] _ (complete d) (by rfl)).mp h₃

lemma second_pair (h : Matches sat 4 i) (hf : forward (descAt i)) :
    let d := descAt i
    ∃ (c : SCfg) (b z : Entry), c.workTapes = (init d).workTapes ∧ c.state ≠ some d.q₀ ∧
      fires d c (some 0) b ∧ fires d c (some 1) z := by
  let d := descAt i
  have ht : varied d (Ladner.clock i 4) (init d) [] := fun s => First.through_four h s
  obtain ⟨c,n,m,v,hp,hw,_,hv,hb⟩ := first_pass hf rfl (complete d) ht
  obtain ⟨b,hr⟩ := hv.fires false (b:=some 0) (by rw [hp];rfl) (by rw [hp];rfl)
  obtain ⟨z,hs⟩ := hv.fires true (b:=some 1) (by rw [hp];rfl) (by rw [hp];rfl)
  refine ⟨c,b,z,hw,?_,hr,hs⟩
  intro he
  have hc : c = offset (init d) := by
    cases c
    simp only [SCfg.mk.injEq,offset] at *
    exact ⟨he,hp,hw⟩
  rw [hc] at hb
  exact cannot_reset h hf hb

lemma two_ones {z : Entry} (ha : takes d none a) (hb : passes d 0 b) (hz : passes d 1 z)
    (he : takes d (some 1) e) (hn : e ≠ z) : 44 + 3*tapeBonus d ≤ liveSpend d := by
  have hc := four_spend ha.1.1 hb.1.1.1 hz.1.1.1 he.1.1
    (ha.ne hb.1 (by decide)) (ha.ne hz.1 (by decide)) (hb.1.ne hz.1 (by decide))
    (he.ne ha (by decide)) (he.ne hb.1 (by decide)) hn
  have ca := blank_fee ha
  have cb := live_move hb
  have cz := live_move hz
  have ce := live_bit he
  omega

lemma two_pairs {x z : Entry} (ha : a ∈ d.table) (hx : x ∈ d.table)
    (hb : b ∈ d.table) (hz : z ∈ d.table)
    (hax : a ≠ x) (hbz : b ≠ z) (hab : a ≠ b) (haz : a ≠ z)
    (he : origin a = origin x) (hf : origin b = origin z) :
    distinctSpend d + value (origin b) + value (origin a) ≤ repeatedSpend d := by
  let T := d.table.toFinset
  have ha' : a ∈ T := List.mem_toFinset.mpr ha
  have hx' : x ∈ T := List.mem_toFinset.mpr hx
  have hb' : b ∈ T := List.mem_toFinset.mpr hb
  have hz' : z ∈ T := List.mem_toFinset.mpr hz
  have h := duplicate (T:=T.erase a) (mem_erase.mpr ⟨hab.symm,hb'⟩)
    (mem_erase.mpr ⟨haz.symm,hz'⟩) hbz hf
  rw [discard_duplicate hx' hax he] at h
  change (∑ s ∈ T.image origin, value s) + _ + _ ≤ ∑ r ∈ T, value (origin r)
  rw [←sum_erase_add T _ ha']
  exact Nat.add_le_add_right h _

lemma origin_state {c : SCfg} {x : Option ℕ} (hr : fires d c x r) :
    some (origin r).1 = c.state := by
  obtain ⟨q,hq,he,_⟩ := hr
  rw [origin,(locate_spec he).2,hq]

lemma source_base {n : Option ℕ} (hr : takes d n r) :
    8*(origin r).1 + (if d.tapes = 0 then 1 else 13) ≤ value (origin r) := by
  rw [value,sourceCost,origin]
  have ht := hr.2
  split
  · omega
  next h =>
    have hw : r.1.work ≠ [] := by intro he; rw [he] at ht; exact h ht.symm
    have hu : 6 ≤ workCost r.1.work := by
      unfold workCost
      split <;> first | omega | contradiction
    dsimp only
    omega

lemma forward_spend {x z : Entry} (h : Matches sat 4 i) (hf : forward (descAt i))
    (ha : fires (descAt i) (init (descAt i)) none a)
    (hx : fires (descAt i) (init (descAt i)) (some 1) x)
    (hb : passes (descAt i) 0 b) (hz : passes (descAt i) 1 z) :
    let d := descAt i
    (if d.tapes = 0 then 10 else 34) + distinctSpend d ≤ repeatedSpend d ∧
      44 + 3*tapeBonus d ≤ liveSpend d := by
  let d := descAt i
  obtain ⟨c,r,s,hw,hs,hr,hu⟩ := second_pair h hf
  have hc : adequate d c := by unfold adequate; rw [hw]; exact complete _
  have ha' := ha.takes (complete d)
  have hx' := hx.takes (complete d)
  have hr' := hr.takes hc
  have hu' := hu.takes hc
  have hv {e : Entry} {t : Option ℕ} (he : fires d (init d) t e)
      {f : Entry} {j : Option ℕ} (hf : fires d c j f) : (origin e).1 ≠ (origin f).1 := by
    intro hh
    apply hs
    rw [←origin_state hf,←hh,origin_state he]
    rfl
  have hd := two_pairs ha'.1.1 hx'.1.1 hr'.1.1 hu'.1.1
    (ha'.ne hx' (by decide)) (hr'.ne hu' (by decide)) (ha'.ne hr' (by decide))
    (ha'.ne hu' (by decide)) (coincident ha hx) (coincident hr hu)
  constructor
  · have hn := hv ha hr
    have hh := source_base ha'
    have hi := source_base hr'
    split_ifs at * <;> omega
  by_cases he : x = z
  · apply two_ones ha' hb hz hu'
    intro hu
    exact hv hx ‹fires d c (some 1) s› (by rw [he,hu])
  exact two_ones ha' hb hz hx' he


lemma offset_zero (t : ℕ) {c : SCfg} (hc : adequate d c) (hp : c.inputPos = 3)
    (hb : passes d 0 b) (hu : ∀ r, takes d (some 0) r → r=b)
    (o : List ℕ) :
    observed d [1,0,0] t c o ↔ observed d [1,0,0,0] t (offset c) o := by
  apply shift_suffix (n:=3) (by decide) _ _ _ _ _ _ hc hp.ge
  · intro p h
    obtain ⟨k,rfl⟩ : ∃ k, p = k+3 := ⟨p-3,by omega⟩
    cases k with
    | zero => rfl
    | succ k => simp [inputSymbol,List.drop_eq_nil_of_le]
  intro r hr
  rw [hu r hr,hb.2.1]
  decide

lemma repeat_zero {t : ℕ} {c : SCfg} (hc : adequate d c) (hp : c.inputPos = 2)
    (hb : passes d 0 b) (hu : ∀ r, takes d (some 0) r → r=b) (hi : inert d b.2)
    (hr : fires d c (some 0) b) (o : List ℕ)
    (h : observed d [1,0,0] (t+1) c o) :
    observed d [1,0,0,0] (t+1+1) c o := by
  let u := runAct c (some 0) b
  have hp' : u.inputPos = 3 := by simp [u,runAct,hp,hb.2.1,moveInput]
  have hc' : adequate d u := correct_width hc _ _
  have h₁ : observed d [1,0,0] t u (o++b.2.output.toList) :=
    (hr.next (by rw [hp]; rfl : inputSymbol [1,0,0] c.inputPos = some 0)).mp h
  apply (hr.next (by rw [hp];rfl : inputSymbol [1,0,0,0] c.inputPos = some 0)).mpr
  change observed d [1,0,0,0] (t+1) u _
  have hy : inputSymbol [1,0,0] u.inputPos = some 0 := by rw [hp'];rfl
  have hn : inputSymbol [1,0,0,0] u.inputPos = some 0 := by rw [hp'];rfl
  by_cases he : ∃ r, fires d u (some 0) r
  · obtain ⟨r,he⟩ := he
    rw [hu r (he.takes hc')] at he
    have ho : b.2.output = none := by
      cases t with
      | zero =>
        have hs : b.2.state.isNone = true := congrArg Prod.snd h₁
        exact (hb.2.2 (Option.isNone_iff_eq_none.mp hs)).elim
      | succ t =>
        have hl := limit ((he.next hy).mp h₁)
        cases hz : b.2.output with
        | none => rfl
        | some j => simp [hz] at hl
    have hm : runAct u (some 0) b = offset u := by
      unfold runAct offset
      rw [inert.apply (r:=b) hi hc',hp',hb.2.1]
      rfl
    rw [he.next hn,hm,ho]
    rw [ho] at h₁
    simp only [Option.toList_none,List.append_nil] at h₁ ⊢
    exact (offset_zero t hc' hp' hb hu _).mp h₁
  apply (Fourth.silent he hn).mpr
  exact (Fourth.silent he hy).mp (later (Nat.le_succ _) h₁)

lemma insert_zero {t : ℕ} {c : SCfg} (hc : adequate d c) (hp : c.inputPos ≤ 2)
    (hb : passes d 0 b) (hu : ∀ r, takes d (some 0) r → r=b) (hi : inert d b.2)
    (o : List ℕ) (h : observed d [1,0,0] t c o) :
    observed d [1,0,0,0] (t+1) c o := by
  induction t generalizing c o with
  | zero => exact later (t:=0) (by decide) h
  | succ t ih =>
    let s := inputSymbol [1,0,0] c.inputPos
    have hy : inputSymbol [1,0,0] c.inputPos = s := rfl
    have hn : inputSymbol [1,0,0,0] c.inputPos = s := by
      unfold s
      generalize c.inputPos = n at *
      interval_cases n <;> rfl
    by_cases he : ∃ r, fires d c s r
    · obtain ⟨r,he⟩ := he
      by_cases ha : c.inputPos = 2
      · have hs : s = some 0 := by unfold s; rw [ha];rfl
        rw [hs] at he
        rw [hu r (he.takes hc)] at he
        exact repeat_zero hc ha hb hu hi he o h
      have ht : (runAct c s r).inputPos ≤ 2 := by
        simp only [runAct]
        cases r.2.inputTape <;> simp only [moveInput] <;> (try split) <;> omega
      exact (he.next hn).mpr (ih (correct_width hc _ _) ht _ ((he.next hy).mp h))
    exact (Fourth.silent he hn).mpr ((Fourth.silent he hy).mp h)

theorem zero_changes (h : Matches sat 4 i)
    (hb : passes (descAt i) 0 b) (hu : ∀ r, takes (descAt i) (some 0) r → r=b) :
    ¬inert (descAt i) b.2 := by
  intro hi
  let d := descAt i
  have h₃ : observed d [1,0,0] (Ladner.clock i 3) (init d) [] :=
    (matched h (w:=[true,false,false]) (by decide)).mpr (three _ _)
  have h₄ : ¬ observed d [1,0,0,0] (Ladner.clock i 4) (init d) [] :=
    (First.through_four h false).2
  have he := insert_zero (complete d) (show 1 ≤ 2 by decide) hb hu hi [] h₃
  have hp : 0 < Ladner.clock i 3 := by change 0 < 8^i; positivity
  have := clocks h
  exact h₄ (later (by omega) he)


lemma five_spend {u z : Entry} (ha : a ∈ d.table) (hb : b ∈ d.table)
    (hz : z ∈ d.table) (he : e ∈ d.table) (hu : u ∈ d.table)
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (hea : e ≠ a) (heb : e ≠ b)
    (hez : e ≠ z) (hua : u ≠ a) (hub : u ≠ b) (huz : u ≠ z) (hue : u ≠ e) :
    premium a + premium b + premium z + premium e + premium u ≤ liveSpend d := by
  have hl : ({u,e,a,b,z} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,ha,hb,hz,he,hu]
  have ht := sum_le_sum_of_subset (f:=premium) hl
  simp [hab,haz,hbz,hea,heb,hez,hua,hub,huz,hue] at ht
  change _ ≤ liveSpend d at ht
  omega

lemma fee_pair (ha : a ∈ d.table) (hb : b ∈ d.table) (hne : a ≠ b) :
    tax a + tax b ≤ fees d := by
  have hl : ({a,b} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb]
  simpa [fees,hne] using sum_le_sum_of_subset (f:=tax) hl

lemma taxed {s : ℕ} (ha : takes d (some s) a) (hn : ¬inert d a.2) :
    8 ≤ tax a ∧ d.tapes ≠ 0 := by
  have hu : ¬unchanged a.2 := fun h => hn (.inr h)
  rw [tax,ite_eq_left ha.1.2.2,device,ite_eq_right hu]
  exact ⟨by omega,fun h => hn (.inl h)⟩

lemma backward (hf : ¬forward d) (hb : passes d 0 b) : tax b + 2 ≤ fees d := by
  unfold forward at hf
  push Not at hf
  obtain ⟨r,hr,hm⟩ := hf
  apply le_trans _ (fee_pair hb.1.1.1 hr.1.1 (hb.1.ne hr (by decide)))
  by_cases he : r.2.inputTape = .neg
  · have ht : 2 ≤ tax r := by
      rw [tax,ite_eq_left hr.1.2.2,ite_eq_left he]; omega
    omega
  have := (taxed hr (hm he)).1
  omega

lemma input_pair {t : ℕ} {c : SCfg} {o : List ℕ} (hc : adequate d c)
    (hp : c.inputPos ≤ 2) (hv : varied d t c o) :
    ∃ r s, takes d (some 0) r ∧ takes d (some 1) s ∧ origin r = origin s := by
  induction t generalizing c o with
  | zero => exact (Nat.lt_irrefl _ hv.pos).elim
  | succ t ih =>
    by_cases he : c.inputPos = 2
    · obtain ⟨r,hr⟩ := hv.fires false (b:=some 0) (by rw [he];rfl) (by rw [he];rfl)
      obtain ⟨s,hs⟩ := hv.fires true (b:=some 1) (by rw [he];rfl) (by rw [he];rfl)
      exact ⟨r,s,hr.takes hc,hs.takes hc,coincident hr hs⟩
    let b := inputSymbol [1] c.inputPos
    have hy (s k : ℕ) : inputSymbol [1,s,k,0] c.inputPos = b := by
      unfold b
      rcases (show c.inputPos = 0 ∨ c.inputPos = 1 by omega) with h|h <;> rw [h] <;> rfl
    obtain ⟨r,hr⟩ := hv.fires false (hy _ _) (hy _ _)
    have hq : (runAct c b r).inputPos ≤ 2 := by
      simp only [runAct]
      cases r.2.inputTape <;> simp only [moveInput] <;> (try split) <;> omega
    apply ih (o:=o++r.2.output.toList) (correct_width hc b r) hq
    intro s
    exact ⟨(hr.next (hy _ _)).mp (hv s).1,mt (hr.next (hy _ _)).mpr (hv s).2⟩

/-- The part of the encoding above the distinct-source charges is
mandatory even when all sources are counted, including unreachable rows. -/
theorem compulsory (h : Matches sat 4 i) :
    2*distinctSpend (descAt i) + 266 ≤ (Ladner.word i).length := by
  let d := descAt i
  have hnil : Accepts d [] (Ladner.clock i 0) := (matched h (w:=[]) (by simp)).mpr nil_yes
  have hv : varied d (Ladner.clock i 4) (init d) [] := fun s => First.through_four h s
  obtain ⟨a,ha⟩ := initial hnil
  obtain ⟨x,hx⟩ := initial (First.through_four h true).1
  change fires d (init d) none a at ha
  change fires d (init d) (some 1) x at hx
  have ha' := ha.takes (complete d)
  have hx' := hx.takes (complete d)
  obtain ⟨b,hb⟩ : ∃ b, passes d 0 b := crossing h false
  obtain ⟨z,hz⟩ : ∃ z, passes d 1 z := crossing h true
  have hs := source_base ha'
  have hw := aggregate_spend i h
  change 2*(repeatedSpend d + 2*(liveSpend d + 2 + fees d)) + 2 + 4*d.tapes + 4*d.q₀ ≤
    (Ladner.word i).length at hw
  change 2*distinctSpend d + 266 ≤ _
  obtain ⟨p,q,hp,hq,hpair⟩ := input_pair (complete d) (show 1 ≤ 2 by decide) hv
  have hd := two_pairs ha'.1.1 hx'.1.1 hp.1.1 hq.1.1
    (ha'.ne hx' (by decide)) (hp.ne hq (by decide)) (ha'.ne hp (by decide))
    (ha'.ne hq (by decide)) (coincident ha hx) hpair
  have hbase := source_base hp
  have ha₀ := blank_fee ha'
  have hb₀ := live_move hb
  have hz₀ := live_move hz
  have hab := ha'.ne hb.1 (by decide)
  have haz := ha'.ne hz.1 (by decide)
  have hbz := hb.1.ne hz.1 (by decide)
  have ht := fee_pair hb.1.1.1 hz.1.1.1 hbz
  by_cases hone : ∀ r, takes d (some 1) r → r=z
  · have hz' : fires d (init d) (some 1) z := by rw [←hone x hx'];exact hx
    have hn : ¬inert d z.2 := by
      intro hu
      have hf : forward d := by
        intro r hr
        rw [hone r hr]
        exact ⟨by rw [hz.2.1];decide,hu⟩
      obtain ⟨c,r,s,he,hn,_,hr⟩ := second_pair h hf
      have hc : adequate d c := by unfold adequate;rw [he];exact complete _
      rw [hone s (hr.takes hc)] at hr
      exact hn (hr.place hz' rfl).1
    obtain ⟨htax,hp⟩ := taxed hz.1 hn
    rw [ite_eq_right hp] at hs hbase
    obtain ⟨e,he,hea⟩ : ∃ e, takes d none e ∧ e ≠ a := by
      by_contra! he
      apply Fourth.failure (i:=i) _ h
      refine ⟨?_,fun r s hr hs => (hone r hr).trans (hone s hs).symm,?_⟩
      · intro r s hr hs
        rw [he _ hr,he _ hs]
      intro r hr
      rw [hone r hr]
      exact hz.2
    have hₑ := blank_fee he
    have heb := he.ne hb.1 (by decide)
    have hez := he.ne hz.1 (by decide)
    by_cases hzero : ∀ r, takes d (some 0) r → r=b
    · have hl := four_spend ha'.1.1 hb.1.1.1 hz.1.1.1 he.1.1 hab haz hbz hea heb hez
      have := (taxed hb.1 (zero_changes h hb hzero)).1
      omega
    push Not at hzero
    obtain ⟨u,hu,hub⟩ := hzero
    have hl := five_spend ha'.1.1 hb.1.1.1 hz.1.1.1 he.1.1 hu.1.1 hab haz hbz hea heb hez
      (hu.ne ha' (by decide)) hub (hu.ne hz.1 (by decide)) (hu.ne he (by decide))
    have := live_bit hu
    omega
  push Not at hone
  obtain ⟨e,he,hez⟩ := hone
  have hl := two_ones ha' hb hz he hez
  by_cases hzero : ∀ r, takes d (some 0) r → r=b
  · obtain ⟨htax,hp⟩ := taxed hb.1 (zero_changes h hb hzero)
    rw [ite_eq_right hp] at hs hbase
    omega
  push Not at hzero
  obtain ⟨u,hu,hub⟩ := hzero
  have hc := five_spend ha'.1.1 hb.1.1.1 hz.1.1.1 he.1.1 hu.1.1 hab haz hbz
    (he.ne ha' (by decide)) (he.ne hb.1 (by decide)) hez
    (hu.ne ha' (by decide)) hub (hu.ne hz.1 (by decide)) (hu.ne he (by decide))
  have hh := live_bit hu
  have hh' := live_bit he
  by_cases hf : forward d
  · have hm := (forward_spend h hf ha hx hb hz).1
    change (if d.tapes = 0 then 10 else 34) + distinctSpend d ≤ repeatedSpend d at hm
    unfold tapeBonus at *
    split_ifs at hm hh hh' hb₀ hz₀ <;> omega
  have := backward hf hb
  unfold tapeBonus at *
  split_ifs at hs hbase hh hh' hb₀ hz₀ <;> omega

theorem budget (h : Matches sat 4 i) {p : ℕ} (hp : p ≤ 12) :
    (4*p+2)*(pool (descAt i)).card + 266 ≤ (Ladner.word i).length + 4*rebate p := by
  have hx := compulsory h
  unfold distinctSpend at hx
  have hy := priced (pool (descAt i)) hp
  rw [show 4*p+2 = 2*(2*p+1) by omega,mul_assoc]
  omega

theorem ten (h : Matches sat 4 i) :
    42*(pool (descAt i)).card + 162 ≤ (Ladner.word i).length := by
  have hh := budget h (show 10 ≤ 12 by decide)
  rw [rebate_ten] at hh
  omega

theorem twelve (h : Matches sat 4 i) :
    50*(pool (descAt i)).card + 90 ≤ (Ladner.word i).length := by
  have hh := budget h (show 12 ≤ 12 by decide)
  rw [rebate_twelve] at hh
  omega

set_option exponentiation.threshold 500

theorem small (hi : i+1 < 2^397) (h : Matches sat 4 i) :
    (pool (descAt i)).card ≤ 5 := by
  have hw : (Ladner.word i).length ≤ 396 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have := ten h
  omega

theorem medium (hi : i+1 < 2^493) (h : Matches sat 4 i) :
    (pool (descAt i)).card ≤ 7 := by
  have hw : (Ladner.word i).length ≤ 492 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have := ten h
  omega

end QGCT.FinerPool
