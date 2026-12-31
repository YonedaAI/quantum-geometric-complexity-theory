module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# The obstruction at a unique productive zero transition
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.Longer.Zero

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (Edit observed limited)

variable {i t s m : ℕ} {d : Desc} {c : SCfg} {b : Option ℕ} {a u e : Entry} {o x y : List ℕ}

def found (d : Desc) (b : Option ℕ) (r : Entry) :=
  takes d b r ∧ locate d r.1 = some r

def singled (d : Desc) (b : Option ℕ) (r : Entry) :=
  ∀ e, found d b e → e = r

def two (d : Desc) (a e : Entry) :=
  ∀ r, found d (some 1) r → r = a ∨ r = e

/-- Consequences of the budget when two blank keys are available.
Here a is the initial action on one, e the other action, u the unique action on zero. -/
structure Tight (d : Desc) (a e u : Entry) : Prop where
  tape : d.tapes = 1
  initial : d.q₀ = 0
  zero : u.1.state = 0
  next : a.2.inputTape = .zero → a.2.state = some e.1.state → e.1.state = 0
  left : a.2.inputTape = .neg → ∀ r, found d none r → r.2.inputTape ≠ .pos
  mark : (∑ r ∈ d.table.toFinset, spend .mark r.2) ≤ 4
  neg : (∑ r ∈ d.table.toFinset, spend .left r.2) ≤ 2
  pos : (∑ r ∈ d.table.toFinset, spend .right r.2) ≤ 2

lemma fired (h : fires d c b a) (hc : adequate d c) : found d b a := by
  refine ⟨h.takes hc,?_⟩
  obtain ⟨q,_,he,_⟩ := h
  rwa [(locate_spec he).2]

lemma zero_fire (hu : singled d b a) (hc : adequate d c) (h : ∃ r, fires d c b r) :
    fires d c b a := by
  obtain ⟨r,hr⟩ := h
  exact hu r (fired hr hc) ▸ hr

lemma same (h : fires d c b a) {c' : SCfg} (h' : fires d c' b a) :
    c.state = c'.state ∧ c.workTapes.map Tape.read = c'.workTapes.map Tape.read := by
  obtain ⟨q,hq,ha,_⟩ := h
  obtain ⟨q',hq',hb,_⟩ := h'
  have hh := (locate_spec ha).2.symm.trans (locate_spec hb).2
  simp only [Key.mk.injEq] at hh
  exact ⟨hq.trans ((congrArg some hh.1).trans hq'.symm),hh.2.2⟩


lemma hundred : [true,false,false] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  simp only [cnfDecoder, Decoder.list, frames_cons, frames_nil, undelimit,
    dropDelimited, List.map_cons, List.map_nil]
  rfl

lemma grow (h : observed d x t c o) (ht : t ≤ s) : observed d x s c o := by
  induction s,ht using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    let z := (stepOut d x)^[s] (c,o)
    have hs : z.1.state = none := Option.isNone_iff_eq_none.mp (congrArg Prod.snd ih)
    rw [observed,Function.iterate_succ_apply',stepOut_of_state_eq_none hs]
    exact ih

lemma paid (h : observed d x t c o) : o = [] ∨ o = [1] := by
  induction t generalizing c o with
  | zero => exact .inr (congrArg Prod.fst h)
  | succ t ih =>
    rw [observed,Function.iterate_succ_apply] at h
    have hh := ih (o:=(stepOut d x (c,o)).2) (c:=(stepOut d x (c,o)).1) h
    cases o with
    | nil => exact .inl rfl
    | cons v vs =>
      simp only [stepOut,List.cons_append,List.cons_ne_nil,false_or,List.cons.injEq,
        List.append_eq_nil_iff] at hh
      exact .inr (by rw [hh.1,hh.2.1])

def contrast (d : Desc) (x y : List ℕ) (t : ℕ) (c : SCfg) (o : List ℕ) :=
  observed d x t c o ∧ ¬observed d y t c o

lemma must (h : contrast d x y t c o)
    (hx : inputSymbol x c.inputPos = b) (hy : inputSymbol y c.inputPos = b) :
    ∃ e, fires d c b e := by
  cases t with
  | zero => exact (h.2 h.1).elim
  | succ t =>
    by_contra hn
    exact h.2 ((Fourth.silent hn hy).mpr ((Fourth.silent hn hx).mp h.1))

lemma proceed (h : contrast d x y (t+1) c o) (ha : fires d c b a)
    (hx : inputSymbol x c.inputPos = b) (hy : inputSymbol y c.inputPos = b) :
    contrast d x y t (runAct c b a) (o ++ a.2.output.toList) :=
  ⟨(ha.next hx).mp h.1,mt (ha.next hy).mpr h.2⟩

lemma clock_lb (h : Matches sat 4 i) {s : ℕ} (hs : 0 < s) : 8 ≤ Ladner.clock i s := by
  have hi : 2 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  exact (show 8 ≤ (2*s+2)^2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) hi)

lemma clock_grow (i : ℕ) (ht : t ≤ s) : Ladner.clock i t ≤ Ladner.clock i s :=
  Nat.pow_le_pow_left (by omega : 2*t+2 ≤ 2*s+2) i

abbrev yes : List ℕ := [1,0,0]
abbrev no : List ℕ := [1,0,0,0]

lemma gap (h : Matches sat 4 i) :
    contrast (descAt i) yes no (Ladner.clock i 4) (init (descAt i)) [] :=
  ⟨grow (t:=Ladner.clock i 3) ((matched h (w:=[true,false,false]) (by decide)).mpr hundred)
    (clock_grow i (by decide)), (First.through_four h false).2⟩


/-- First steps shared by all words beginning in 1. -/
structure Before (d : Desc) (n : ℕ) (c : SCfg) (o : List ℕ) : Prop where
  width : adequate d c
  test : ∀ x : List ℕ, x.head? = some 1 → ∀ t, Accepts d x (t+n) ↔ observed d x t c o

variable {n : ℕ}

lemma first (ha : fires d (init d) (some 1) a) :
    Before d 1 (runAct (init d) (some 1) a) a.2.output.toList := by
  refine ⟨correct_width (complete _) _ _,?_⟩
  intro x hx t
  exact ha.next (o:=[]) hx

lemma Before.step (hb : Before d n c o) (ha : fires d c b a)
    (hx : ∀ x : List ℕ, x.head? = some 1 → inputSymbol x c.inputPos = b) :
    Before d (n+1) (runAct c b a) (o ++ a.2.output.toList) := by
  refine ⟨correct_width hb.width _ _,?_⟩
  intro x hh t
  rw [show t+(n+1) = t+1+n by omega,hb.test x hh,ha.next (hx x hh)]

lemma Before.gap (hb : Before (descAt i) n c o) (hn : n ≤ 4) (h : Matches sat 4 i) :
    contrast (descAt i) yes no (Ladner.clock i 4-n) c o := by
  have hw := clock_lb h (s:=4) (by decide)
  have hh := Zero.gap h
  rw [show Ladner.clock i 4 = Ladner.clock i 4-n+n by omega] at hh
  exact ⟨(hb.test yes rfl _).mp hh.1,mt (hb.test no rfl _).mpr hh.2⟩

lemma after_one (ha : a.2.inputTape = .pos) (c : SCfg) (b : ℕ) :
    (runAct c (some b) a).inputPos = c.inputPos+1 := by
  simp [runAct,ha,moveInput]

def forward (f : Edit) : Transit.Forbidden :=
  if f.2 = .neg then .right else .left

lemma bears (f : Edit) : Transit.bans (forward f) f := by
  unfold forward
  cases h : f.2 <;> simp [Transit.bans,h]

def steady : List Tape → List Edit → Prop
  | [],_ => True
  | _::_,[] => True
  | v::vs,f::fs => Transit.safe (forward f) v ∧ steady vs fs

lemma clean_steady (n : ℕ) (es : List Edit) :
    steady (List.replicate n zeroTape) es := by
  induction n generalizing es with
  | zero => trivial
  | succ n ih =>
    cases es with
    | nil => trivial
    | cons f fs =>
      rw [List.replicate_succ,steady]
      exact ⟨by unfold forward;split <;> rfl,ih fs⟩

lemma advance {ts : List Tape} {es : List Edit} (h : steady ts es) :
    steady (applyTapes ts es) es ∧
      (applyTapes ts es).map Tape.read = Transit.visible (ts.map Tape.read) es := by
  induction ts generalizing es with
  | nil => exact ⟨trivial,rfl⟩
  | cons v vs ih =>
    cases es with
    | nil => exact ⟨trivial,rfl⟩
    | cons f fs =>
      rw [steady] at h
      obtain ⟨hv,he⟩ := Transit.applied h.1 (bears f)
      obtain ⟨hh,ht⟩ := ih h.2
      exact ⟨⟨hv,hh⟩,by simp only [applyTapes,List.map_cons,Transit.visible,he,ht]⟩


lemma no_stay (ha : fires d (init d) (some 1) a)
    (hm : a.2.inputTape = .zero) (hf : fresh d (runAct (init d) (some 1) a))
    (hc : fresh d c) (hp : c.inputPos = 1) (hs : steady c.workTapes a.2.workTapes)
    (h : contrast d yes no t c o) : False := by
  induction t generalizing c o with
  | zero => exact h.2 h.1
  | succ t ih =>
    have hu : inputSymbol yes c.inputPos = some 1 := by rw [hp]; rfl
    have hv : inputSymbol no c.inputPos = some 1 := by rw [hp]; rfl
    obtain ⟨ht,he⟩ := advance hs
    refine ih ?_ ?_ ht (proceed h (ha.again hc) hu hv)
    · refine ⟨hf.1,?_⟩
      change (applyTapes c.workTapes a.2.workTapes).map Tape.read = _
      have hw : steady (init d).workTapes a.2.workTapes := clean_steady _ _
      rw [he,hc.2,← (advance hw).2]
      exact hf.2
    simp [runAct,moveInput,hm,hp]

lemma first_cross {t : ℕ} (hc : adequate d c) (hp : c.inputPos ≤ 1)
    (h : contrast d yes no t c o) :
    ∃ a, found d (some 1) a ∧ a.2.inputTape = .pos := by
  induction t generalizing c o with
  | zero => exact (h.2 h.1).elim
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le hp with hp|hp
    · have hx : c.inputPos = 0 := by omega
      have hu : inputSymbol yes c.inputPos = none := by rw [hx];rfl
      have hv : inputSymbol no c.inputPos = none := by rw [hx];rfl
      obtain ⟨e,he⟩ := must h hu hv
      refine ih (correct_width hc _ _) ?_ (proceed h he hu hv)
      cases hh : e.2.inputTape <;> simp [runAct,hx,hh,moveInput]
    have hu : inputSymbol yes c.inputPos = some 1 := by rw [hp];rfl
    have hv : inputSymbol no c.inputPos = some 1 := by rw [hp];rfl
    obtain ⟨e,he⟩ := must h hu hv
    by_cases hh : e.2.inputTape = .pos
    · exact ⟨e,fired he hc,hh⟩
    refine ih (correct_width hc _ _) ?_ (proceed h he hu hv)
    cases hm : e.2.inputTape <;> simp [runAct,hp,hm,moveInput] at hh ⊢

lemma other_right (h : Matches sat 4 i) (he : two (descAt i) a e)
    (hm : a.2.inputTape ≠ .pos) : e.2.inputTape = .pos := by
  obtain ⟨r,hr,hr'⟩ := first_cross (complete _) le_rfl (gap h)
  rcases he r hr with rfl|rfl
  · contradiction
  exact hr'

lemma switch (h : Matches sat 4 i) (ha : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : two (descAt i) a e) (hm : a.2.inputTape = .zero) :
    fires (descAt i) (runAct (init (descAt i)) (some 1) a) (some 1) e ∧
      e.2.inputTape = .pos := by
  have hp : (runAct (init (descAt i)) (some 1) a).inputPos = 1 := by
    simp [runAct,hm,moveInput,init]
  have h₀ := first ha
  obtain ⟨r,hr⟩ := must (b:=some 1) (h₀.gap (by decide) h) (by rw [hp];rfl) (by rw [hp];rfl)
  refine ⟨?_,other_right h he (by rw [hm];decide)⟩
  rcases he r (fired hr h₀.width) with rfl|rfl
  · have hf := hr.place ha rfl
    exact (no_stay ha hm hf ⟨rfl,rfl⟩ rfl (clean_steady _ _) (gap h)).elim
  exact hr


/-- Crossing the two zeros of 100 without halting forces a silent reset of their key. -/
lemma zero_reset (h : Matches sat 4 i) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hb : Before (descAt i) n c o)
    (hn : n ≤ 3) (hp : c.inputPos = 2) :
    fires (descAt i) c (some 0) u ∧
    fires (descAt i) (runAct c (some 0) u) (some 0) u ∧ u.2.output = none := by
  have h₀ := hb.gap (by omega) h
  have hw := clock_lb h (s:=4) (by decide)
  obtain ⟨t,ht⟩ : ∃ t, Ladner.clock i 4-n = t+2 := ⟨Ladner.clock i 4-n-2,by omega⟩
  rw [ht] at h₀
  have hx : inputSymbol yes c.inputPos = some 0 := by rw [hp];rfl
  have hy : inputSymbol no c.inputPos = some 0 := by rw [hp];rfl
  have h₁ := zero_fire hz hb.width (must h₀ hx hy)
  have h₂ := proceed h₀ h₁ hx hy
  have hx' : inputSymbol yes (runAct c (some 0) u).inputPos = some 0 := by
    rw [after_one hu,hp]; rfl
  have hy' : inputSymbol no (runAct c (some 0) u).inputPos = some 0 := by
    rw [after_one hu,hp]; rfl
  have h₃ := zero_fire hz (correct_width hb.width _ _) (must h₂ hx' hy')
  refine ⟨h₁,h₃,?_⟩
  have hh := Fourth.limit (proceed h₂ h₃ hx' hy').1
  cases he : u.2.output with
  | none => rfl
  | some v => simp [he] at hh

variable {v : Entry}


lemma blank_paid (hs : singled d none v) (hc : adequate d c) (h : observed d [] t c []) :
    v.2.output = some 1 := by
  induction t generalizing c with
  | zero => cases h
  | succ t ih =>
    have hf : fires d c none v := by
      apply zero_fire hs hc
      by_contra hn
      have := (Fourth.silent hn (empty_at _)).mp h
      contradiction
    have ha := (hf.next (empty_at _)).mp h
    cases he : v.2.output with
    | none =>
      rw [he] at ha
      exact he.symm.trans (ih (correct_width hc _ _) ha)
    | some x =>
      rw [he] at ha
      simpa using paid ha

lemma blank_no_return (h : Matches sat 4 i) (hs : singled (descAt i) none v) :
    fires (descAt i) (init (descAt i)) none v ∧ v.2.output = some 1 ∧
      ¬fresh (descAt i) (runAct (init (descAt i)) none v) := by
  have hi : 1 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  have he : 2 ≤ Ladner.clock i 0 := le_trans (by decide : 2 ≤ (2*0+2)^1)
    (Nat.pow_le_pow_right (by decide) hi)
  have hh : Accepts (descAt i) [] (Ladner.clock i 0) :=
    (matched h (w:=[]) (by decide)).mpr nil_yes
  obtain ⟨t,ht⟩ : ∃ t, Ladner.clock i 0 = t+2 := ⟨_,(Nat.sub_add_cancel he).symm⟩
  rw [ht] at hh
  have hv := zero_fire hs (complete _) (Fourth.initial hh)
  have ho := blank_paid hs (complete _) (t:=t+2) hh
  refine ⟨hv,ho,fun hf => ?_⟩
  have h₁ := (hv.next (o:=[]) (t:=t+1) (empty_at _)).mp hh
  have h₂ := ((hv.again hf).next (empty_at _)).mp h₁
  have := Fourth.limit h₂
  simp [ho] at this


lemma arrive (h : Matches sat 4 i) (ha : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : two (descAt i) a e) (hc : singled (descAt i) none v) :
    ∃ n c o, Before (descAt i) n c o ∧ n ≤ 3 ∧ c.inputPos = 2 := by
  have h₀ := first ha
  let u := runAct (init (descAt i)) (some 1) a
  cases hm : a.2.inputTape with
  | one => exact ⟨_,_,_,h₀,by decide,after_one hm _ _⟩
  | zero =>
    have hp : u.inputPos = 1 := by simp [u,runAct,hm,moveInput,init]
    obtain ⟨hd,hr⟩ := switch h ha he hm
    have h₁ := h₀.step hd (fun x hx => by rw [hp];exact hx)
    exact ⟨_,_,_,h₁,by decide,by rw [after_one hr,hp]⟩
  | neg_one =>
    obtain ⟨hv,_,hx⟩ := blank_no_return h hc
    have hp : u.inputPos = 0 := by simp [u,runAct,hm,moveInput,init]
    have hq (x : List ℕ) : inputSymbol x u.inputPos = none := by rw [hp];rfl
    have hf := zero_fire hc h₀.width (must (h₀.gap (by decide) h) (hq yes) (hq no))
    let z := runAct u none v
    have h₁ := h₀.step hf (fun x _ => hq x)
    have hn : ¬fresh (descAt i) z := fun h' => hx (erase_history h')
    have hw : z.inputPos = 1 := by
      have hl : z.inputPos ≤ 1 := by
        cases hs : v.2.inputTape <;> simp [z,runAct,hp,hs,moveInput]
      by_contra h'
      have hz : z.inputPos = 0 := by omega
      have hf' := zero_fire hc h₁.width (must (b:=none) (h₁.gap (by decide) h)
        (by rw [hz];rfl) (by rw [hz];rfl))
      exact hn (hf'.place hv rfl)
    obtain ⟨r,hr⟩ := must (b:=some 1) (h₁.gap (by decide) h)
      (by rw [hw];rfl) (by rw [hw];rfl)
    rcases he r (fired hr h₁.width) with rfl|rfl
    · exact (hn (hr.place ha rfl)).elim
    have h₂ := h₁.step hr (fun x hx => by rw [hw];exact hx)
    have hm' := other_right h he (by rw [hm];decide)
    exact ⟨_,_,_,h₂,by decide,by rw [after_one hm',hw]⟩


lemma blank_after (h : Matches sat 4 i) (hb : Before (descAt i) n c o)
    (hn : n ≤ 3) (hp : c.inputPos = 2) (hc : singled (descAt i) none v)
    (h₁ : fires (descAt i) c (some 0) u)
    (h₂ : fires (descAt i) (runAct c (some 0) u) (some 0) u)
    (hu : u.2.inputTape = .pos) (hw : u.2.output = none) :
    fresh (descAt i) c ∧ fresh (descAt i) (runAct c (some 0) u) := by
  obtain ⟨hv,hv',_⟩ := blank_no_return h hc
  have he := same h₁ h₂
  have hy : Accepts (descAt i) [1,0] (Ladner.clock i 2) :=
    (matched h (w:=[true,false]) (by decide)).mpr (pair_yes _)
  have hi := clock_lb h (s:=2) (by decide)
  obtain ⟨t,ht⟩ : ∃ t, Ladner.clock i 2 = t+2+n := ⟨Ladner.clock i 2-n-2,by omega⟩
  rw [ht,hb.test [1,0] rfl] at hy
  have hh := (h₁.next (x:=[1,0]) (by rw [hp];rfl)).mp hy
  rw [hw,Option.toList_none,List.append_nil] at hh
  have hx : inputSymbol [1,0] (runAct c (some 0) u).inputPos = none := by rw [after_one hu,hp];rfl
  rcases paid hy with rfl|rfl
  · have hf : fires (descAt i) (runAct c (some 0) u) none v := by
      apply zero_fire hc (correct_width hb.width _ _)
      by_contra hh'
      have := (Fourth.silent hh' hx).mp hh
      contradiction
    have hf' := hf.place hv rfl
    exact ⟨⟨he.1.trans hf'.1,he.2.trans hf'.2⟩,hf'⟩
  have hs := clock_lb h (s:=1) (by decide)
  obtain ⟨s,hst⟩ : ∃ s, Ladner.clock i 1 = s+1+n := ⟨Ladner.clock i 1-n-1,by omega⟩
  have hj : ¬Accepts (descAt i) [1] (Ladner.clock i 1) :=
    mt (matched h (w:=[true]) (by decide)).mp (one_no _)
  rw [hst,hb.test [1] rfl] at hj
  have hf : fires (descAt i) c none v := by
    apply zero_fire hc hb.width
    by_contra hh'
    exact hj ((Fourth.silent hh' (by rw [hp];rfl)).mpr rfl)
  have hf' := hf.place hv rfl
  have hg : fresh (descAt i) (runAct c (some 0) u) :=
    ⟨he.1.symm.trans hf'.1,he.2.symm.trans hf'.2⟩
  have := Fourth.limit (((hv.again hg).next hx).mp hh)
  simp [hv'] at this


/-- A unique blank transition and a unique zero transition are incompatible with
the singleton answers once the leading 1 reaches position 2 within three steps. -/
theorem one_blank (h : Matches sat 4 i) (ha : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : two (descAt i) a e) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hc : singled (descAt i) none v) : False := by
  obtain ⟨n,c,o,hb,hn,hp⟩ := arrive h ha he hc
  obtain ⟨h₁,h₂,hw⟩ := zero_reset h hz hu hb hn hp
  obtain ⟨hf,hg⟩ := blank_after h hb hn hp hc h₁ h₂ hu hw
  obtain ⟨hv,ho,hx⟩ := blank_no_return h hc
  have hu' : fires (descAt i) (init (descAt i)) (some 0) u := by
    obtain ⟨q,hq,he,hl⟩ := h₁
    exact ⟨q,hf.1.symm.trans hq,by rw [←hf.2];exact he,hl⟩
  let z := runAct (init (descAt i)) (some 0) u
  have hz' : fresh (descAt i) z := erase_history hg
  have hv' := hv.again hz'
  have hp' : inputSymbol [0] z.inputPos = none := by
    rw [show z.inputPos = 2 from after_one hu _ _]
    rfl
  let y := runAct z none v
  have hy : ¬ fresh (descAt i) y := fun hy => hx (erase_history hy)
  have hw' : adequate (descAt i) y :=
    correct_width (correct_width (complete _) _ _) _ _
  have hq : inputSymbol [0] y.inputPos = none ∨ inputSymbol [0] y.inputPos = some 0 := by
    match y.inputPos with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | k+2 => exact .inl (by simp [inputSymbol,List.drop_eq_nil_of_le])
  have hi : ¬∃ r, fires (descAt i) y (inputSymbol [0] y.inputPos) r := by
    intro hr
    rcases hq with hq|hq <;> rw [hq] at hr
    · exact hy ((zero_fire hc hw' hr).place hv rfl)
    exact hy ((zero_fire hz hw' hr).place hu' rfl)
  have h₀ : ¬Accepts (descAt i) [0] (Ladner.clock i 1) :=
    mt (matched h (w:=[false]) (by decide)).mp (one_no _)
  have ht := clock_lb h (s:=1) (by decide)
  obtain ⟨t,ht'⟩ : ∃ t, Ladner.clock i 1 = t+3 := ⟨Ladner.clock i 1-3,by omega⟩
  rw [ht'] at h₀
  apply h₀
  apply (hu'.next (o:=[]) (t:=t+2) (by rfl : inputSymbol [0] (init (descAt i)).inputPos =
    some 0)).mpr
  apply (hv'.next hp').mpr
  exact (Fourth.silent hi rfl).mpr (by simp [hw,ho])

/-! ## Translation relative to a tape head -/

/-- Pending blank cells represented explicitly or by the infinite blank tail agree. -/
def tails (x y : List (Option ℕ)) :=
  ∀ n : ℕ, (x.drop n).headD none = (y.drop n).headD none

variable {l r : List (Option ℕ)}

lemma tails.head (h : tails l r) : l.headD none = r.headD none := h 0

lemma tails.tail (h : tails l r) : tails l.tail r.tail := by
  intro n
  have he (z : List (Option ℕ)) : z.tail = z.drop 1 := by cases z <;> rfl
  simpa only [he,List.drop_drop,add_comm 1] using h (n+1)

lemma tails.cons (h : tails l r) (a : Option ℕ) : tails (a::l) (a::r) := by
  rintro (_|n)
  · rfl
  exact h n

def equivalent (w z : Tape) := tails w.left z.left ∧ tails w.right z.right

variable {w z : Tape}

lemma equivalent.read (h : equivalent w z) : w.read = z.read := h.2.head

lemma equivalent.write (h : equivalent w z) (a : Option ℕ) : equivalent (w.write a) (z.write a) :=
  ⟨h.1,h.2.tail.cons _⟩

lemma equivalent.move (h : equivalent w z) (m : SignType) : equivalent (w.move m) (z.move m) := by
  cases m with
  | zero => exact h
  | neg_one =>
    refine ⟨h.1.tail,?_⟩
    change tails (w.left.headD none :: w.right) (z.left.headD none :: z.right)
    rw [h.1.head]
    exact h.2.cons _
  | one =>
    refine ⟨?_,h.2.tail⟩
    change tails (w.read :: w.left) (z.read :: z.left)
    rw [h.read]
    exact h.1.cons _

lemma equivalent.edit (h : equivalent w z) (a : Edit) : equivalent (w.apply a) (z.apply a) := by
  rcases a with ⟨_|b,m⟩
  · exact h.move m
  exact (h.write b).move m

def effect (a : Entry) : Edit := a.2.workTapes.headD (none,.zero)

lemma mono (a : Entry) (w : Tape) : applyTapes [w] a.2.workTapes = [w.apply (effect a)] := by
  unfold effect
  cases a.2.workTapes <;> rfl

def sync (c c' : SCfg) :=
  c.state = c'.state ∧ ∃ w z, c.workTapes = [w] ∧ c'.workTapes = [z] ∧ equivalent w z

variable {c' : SCfg}

lemma sync.read (h : sync c c') :
    c.workTapes.map Tape.read = c'.workTapes.map Tape.read := by
  obtain ⟨_,w,z,hw,hz,he⟩ := h
  simp [hw,hz,he.read]

lemma sync.next (h : sync c c') (b : Option ℕ) (a : Entry) :
    sync (runAct c b a) (runAct c' b a) := by
  obtain ⟨_,w,z,hw,hz,he⟩ := h
  refine ⟨rfl,_,_,?_,?_,he.edit (effect a)⟩ <;> simp only [runAct,hw,hz,mono]

lemma sync.fire (h : sync c c') (ha : fires d c b a) : fires d c' b a := by
  obtain ⟨q,hq,hh,hl⟩ := ha
  exact ⟨q,h.1.symm.trans hq,by rw [←h.read];exact hh,hl⟩

lemma sync.idle (h : sync c c') (hn : ¬∃ a, fires d c b a) :
    ¬∃ a, fires d c' b a := by
  rintro ⟨a,q,hq,hh,hl⟩
  exact hn ⟨a,q,h.1.trans hq,by rw [h.read];exact hh,hl⟩


lemma shifted_pos (hs : c'.inputPos = c.inputPos + 1) (hp : 2 ≤ c.inputPos)
    (a : Entry) (b : Option ℕ) :
    (runAct c' b a).inputPos = (runAct c b a).inputPos + 1 := by
  cases hm : a.2.inputTape <;> simp [runAct,moveInput,hm,hs,show c.inputPos ≠ 0 by omega] <;>
    first | omega | split_ifs <;> omega

/-- On a zero at position 2 a surviving run can only go right, so a matching
translated suffix can be followed without ever reading either prefix again. -/
lemma shift (hz : singled d (some 0) u) (hu : u.2.inputTape = .pos)
    (hy : ∀ p, 2 ≤ p → inputSymbol yes p = inputSymbol y (p+1))
    (hc : adequate d c) (hs : sync c c') (hp : 2 ≤ c.inputPos)
    (hp' : c'.inputPos = c.inputPos + 1) (h : observed d yes t c o) :
    observed d y t c' o := by
  induction t generalizing c c' o with
  | zero =>
    have hr : (o,c.state.isNone) = ([1],true) := h
    rw [hs.1] at hr
    exact hr
  | succ t ih =>
    have hx : inputSymbol y c'.inputPos = inputSymbol yes c.inputPos :=
      by rw [hp',←hy _ hp]
    by_cases hf : ∃ a, fires d c (inputSymbol yes c.inputPos) a
    · obtain ⟨a,ha⟩ := hf
      apply ((hs.fire ha).next hx).mpr
      refine ih (correct_width hc _ _) (hs.next _ _) ?_ (shifted_pos hp' hp _ _) ((ha.next rfl).mp h)
      by_cases he : c.inputPos = 2
      · have hn : inputSymbol yes c.inputPos = some 0 := by rw [he];rfl
        rw [hn] at ha ⊢
        rw [hz _ (fired ha hc),after_one hu]
        omega
      cases hm : a.2.inputTape <;> simp only [runAct,moveInput,hm] <;> first | omega | split <;> omega
    exact (Fourth.silent (hs.idle hf) hx).mpr ((Fourth.silent hf rfl).mp h)

abbrev longer : List ℕ := [1,1,0,0]

lemma extend (p : ℕ) (hp : 2 ≤ p) : inputSymbol yes p = inputSymbol longer (p+1) := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by omega⟩
  rfl

lemma extend_zero (p : ℕ) (hp : 2 ≤ p) : inputSymbol yes p = inputSymbol no (p+1) := by
  obtain ⟨n,rfl⟩ : ∃ n, p = n+2 := ⟨p-2,by omega⟩
  rfl


lemma room (h : Matches sat 4 i) : Ladner.clock i 3+2 ≤ Ladner.clock i 4 := by
  have hi : 1 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  obtain ⟨j,hj⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  rw [hj]
  change 8^(j+1)+2 ≤ 10^(j+1)
  have hh : 8^j ≤ 10^j := Nat.pow_le_pow_left (by decide) _
  have hp : 0 < 8^j := by positivity
  rw [pow_succ,pow_succ]
  omega

lemma remain (h : Matches sat 4 i) (hb : Before (descAt i) n c o) (hn : n ≤ 2) :
    observed (descAt i) yes (Ladner.clock i 3-n) c o := by
  have hw := clock_lb h (s:=3) (by decide)
  apply (hb.test yes rfl _).mp
  rw [Nat.sub_add_cancel (show n ≤ Ladner.clock i 3 by omega)]
  exact (matched h (w:=[true,false,false]) (by decide)).mpr hundred

lemma stationary (v : Tape) (f : Edit) (hf : f.2 = .zero) :
    (v.apply f).apply f = v.apply f := by
  rcases f with ⟨_|a,m⟩ <;> simp only at hf <;> subst m <;> rfl

lemma need_move (h : Matches sat 4 i) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hb : Before (descAt i) n c o)
    (hn : n ≤ 2) (hp : c.inputPos = 2) (ht : (descAt i).tapes = 1) :
    (effect u).2 ≠ .zero := by
  intro hm
  obtain ⟨h₁,h₂,hw⟩ := zero_reset h hz hu hb (by omega) hp
  have hh := remain h hb hn
  have h₃ := clock_lb h (s:=3) (by decide)
  obtain ⟨t,he⟩ : ∃ t, Ladner.clock i 3-n = t+1 := ⟨Ladner.clock i 3-n-1,by omega⟩
  rw [he] at hh
  have hv := (h₁.next (x:=yes) (by rw [hp];rfl)).mp hh
  rw [hw,Option.toList_none,List.append_nil] at hv
  let v := runAct c (some 0) u
  have hsync : sync v (runAct v (some 0) u) := by
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (hb.width.trans ht)
    exact ⟨rfl,a.apply (effect u),a.apply (effect u),by simp [v,runAct,ha,mono],
      by simp [v,runAct,ha,mono,stationary _ _ hm],fun _ => rfl,fun _ => rfl⟩
  have hvp : v.inputPos = 3 := by rw [show v.inputPos = _ from after_one hu c 0,hp]
  have hnew := shift hz hu extend_zero (correct_width hb.width _ _) hsync (by change 2 ≤ v.inputPos;omega)
    (after_one hu _ _) hv
  have h₄ := room h
  apply (First.through_four h false).2
  apply grow (t:=t+2+n) _ (by omega)
  apply (hb.test no rfl _).mpr
  apply (h₁.next (x:=no) (by rw [hp];rfl)).mpr
  apply (h₂.next (x:=no) (by rw [hvp];rfl)).mpr
  rw [hw,Option.toList_none,List.append_nil,List.append_nil]
  exact hnew


structure Segment (d : Desc) (n : ℕ) (c : SCfg) (o : List ℕ) : Prop extends Before d n c o where
  span : n ≤ 2
  pos : c.inputPos = 2
  repeatable : sync (init d) c → ∃ c', sync c c' ∧ c'.inputPos = c.inputPos + 1 ∧
    ∀ x : List ℕ, inputSymbol x 2 = some 1 → ∀ t,
      observed d x (t+n) c o ↔ observed d x t c' (o++o)

lemma simple (ha : fires d (init d) (some 1) a) (hm : a.2.inputTape = .pos) :
    Segment d 1 (runAct (init d) (some 1) a) a.2.output.toList := by
  have hp : (runAct (init d) (some 1) a).inputPos = 2 := after_one hm _ _
  refine ⟨first ha,by decide,hp,fun hs => ⟨_,hs.next _ _,after_one hm _ _,?_⟩⟩
  intro x hx t
  exact (hs.fire ha).next (by rw [hp];exact hx)

lemma double (ha : fires d (init d) (some 1) a) (hm : a.2.inputTape = .zero)
    (he : fires d (runAct (init d) (some 1) a) (some 1) e) (hr : e.2.inputTape = .pos) :
    Segment d 2 (runAct (runAct (init d) (some 1) a) (some 1) e)
      (a.2.output.toList ++ e.2.output.toList) := by
  let s := runAct (init d) (some 1) a
  let z := runAct s (some 1) e
  have hp : s.inputPos = 1 := by simp [s,runAct,init,hm,moveInput]
  have hq : z.inputPos = 2 := by rw [show z.inputPos = _ from after_one hr s 1,hp]
  have hb := (first ha).step he (fun x hx => by rw [hp];exact hx)
  refine ⟨hb,by decide,hq,fun hs => ⟨_,(hs.next _ _).next _ _,?_,?_⟩⟩
  · simp [runAct,hm,hr,moveInput]
  intro x hx t
  have hx' : inputSymbol x z.inputPos = some 1 := by rw [hq];exact hx
  have hx'' : inputSymbol x (runAct z (some 1) a).inputPos = some 1 := by
    rw [show (runAct z (some 1) a).inputPos = z.inputPos by simp [runAct,hm,moveInput]]
    exact hx'
  rw [(hs.fire ha).next hx',((hs.next _ _).fire he).next hx'',List.append_assoc]


/-- A full reset, up to translation of the work tape, would insert a 1 in 100
while preserving acceptance. -/
lemma pump (h : Matches sat 4 i) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hb : Segment (descAt i) n c o)
    (hs : sync (init (descAt i)) c) : False := by
  obtain ⟨c',hc,hp,hh⟩ := hb.repeatable hs
  have hw := clock_lb h (s:=2) (by decide)
  have hn := hb.span
  obtain ⟨s,he⟩ : ∃ s, Ladner.clock i 2 = s+n+n := ⟨Ladner.clock i 2-n-n,by omega⟩
  have h11 : Accepts (descAt i) [1,1] (Ladner.clock i 2) :=
    (matched h (w:=[true,true]) (by decide)).mpr (pair_yes _)
  rw [he,hb.test _ rfl,hh _ rfl] at h11
  have ho : o = [] := by
    have hl := Fourth.limit h11
    rw [List.length_append] at hl
    exact List.length_eq_zero_iff.mp (by omega)
  have ht := remain h hb.toBefore hn
  have hu' := shift hz hu extend hb.width hc hb.pos.ge hp ht
  have h₁ := room h
  have h₂ := clock_lb h (s:=3) (by decide)
  apply (First.through_four h true).2
  apply grow (t:=Ladner.clock i 3-n+n+n) _ (by omega)
  apply (hb.test longer rfl _).mpr
  apply (hh longer rfl _).mpr
  simpa [ho] using hu'

lemma found_state (hf : fires d c b a) : c.state = some a.1.state := by
  obtain ⟨q,hq,hk,_⟩ := hf
  rw [(locate_spec hk).2]
  exact hq

lemma entered (h : Matches sat 4 i) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hb : Segment (descAt i) n c o)
    (ht : (descAt i).tapes = 1) (hq : (descAt i).q₀ = 0) (hk : u.1.state = 0)
    (hw : c.workTapes = [w]) :
    w.read = (w.apply (effect u)).read ∧ (effect u).2 ≠ .zero ∧ ¬equivalent zeroTape w := by
  obtain ⟨h₁,h₂,_⟩ := zero_reset h hz hu hb.toBefore (hb.span.trans (by decide)) hb.pos
  have hm := need_move h hz hu hb.toBefore hb.span hb.pos ht
  have hr := (same h₁ h₂).2
  simp [hw,runAct,mono] at hr
  refine ⟨hr,hm,fun he => pump h hz hu hb ⟨?_,zeroTape,w,?_,hw,he⟩⟩
  · rw [found_state h₁,hk,init,hq]
  simp [init,ht,zeroTape]


/-- The tape may contain data only at the head. -/
def capped (w : Tape) := w.left = [] ∧ w.right.tail = []

lemma clear (h : Transit.safe .mark w) : equivalent zeroTape w := by
  have hg (l : List (Option ℕ)) (hl : Transit.clean l) : tails [] l := by
    intro n
    rw [List.drop_nil]
    exact (Transit.clean.head (xs:=l.drop n)
      (fun a ha => hl a (List.mem_of_mem_drop ha))).symm
  exact ⟨hg _ h.1,hg _ h.2⟩

lemma capped.write (h : capped w) (e : Edit) : capped (e.1.elim w w.write) := by
  cases e.1 with
  | none => exact h
  | some a => exact ⟨h.1,h.2⟩

lemma capped.next (h : capped w) (e : Edit) (he : e.2 = .zero) :
    capped (w.apply e) := by
  rw [Tape.apply,he,Tape.move]
  exact h.write _

lemma capped.clean (h : capped w) (hh : w.read = none) : Transit.safe .mark w := by
  obtain ⟨hl,hr⟩ := h
  change Transit.clean w.left ∧ Transit.clean w.right
  rw [hl]
  refine ⟨by simp [Transit.clean],?_⟩
  rw [Tape.read] at hh
  cases hq : w.right with
  | nil => simp [Transit.clean]
  | cons a l =>
    rw [hq] at hr hh
    change l = [] at hr
    change a = none at hh
    simp [hr,hh,Transit.clean]

lemma reset_head (h : capped w) (m : SignType) (g : Edit)
    (hm : m ≠ g.2) (hg : g.2 ≠ .zero)
    (hr : (w.move m).read = ((w.move m).apply g).read) : w.read = none := by
  obtain ⟨hl,hu⟩ := h
  rcases g with ⟨_|j,k⟩ <;> cases m <;> cases k <;>
    simp [Tape.apply,Tape.move,Tape.read,Tape.write,hl,hu] at hm hg hr ⊢ <;>
    first | exact hr | exact hr.symm

lemma reset_clean (h : capped w) (f g : Edit) (hm : f.2 ≠ g.2) (hg : g.2 ≠ .zero)
    (hr : (w.apply f).read = ((w.apply f).apply g).read) :
    equivalent zeroTape (w.apply f) := by
  have hh := h.write f
  have he := reset_head hh f.2 g hm hg hr
  have hx := hh.clean he
  exact clear (Transit.moved hx (a:=(none,f.2)) (by simp [Transit.bans,Transit.marks])).1


lemma spend_edit (a : Entry) (f : Transit.Forbidden) (hf : f ≠ .mark)
    (ha : ¬Transit.bans f (effect a)) : 2 ≤ spend f a.2 := by
  have hm : effect a ∈ a.2.workTapes := by
    unfold effect at *
    cases he : a.2.workTapes with
    | nil =>
      rw [he] at ha
      cases f <;> simp [Transit.bans,Transit.marks] at ha
    | cons e es => exact List.mem_cons_self
  have hu : edit f (effect a) ∈ a.2.workTapes.map (edit f) := List.mem_map_of_mem hm
  have ht := List.le_sum_of_mem hu
  rw [edit,ite_eq_right ha] at ht
  cases f with
  | mark => contradiction
  | left | right => exact ht

lemma different (hd : Tight d a e u) {r : Entry}
    (hr : takes d (some 1) r) (hu : takes d (some 0) u) (hm : (effect u).2 ≠ .zero) :
    (effect r).2 ≠ (effect u).2 := by
  intro he
  have hn := hr.ne hu (by decide)
  have ht : ({r,u} : Finset Entry) ⊆ d.table.toFinset := by
    simp [subset_iff,hr.1.1,hu.1.1]
  have hw (f : Transit.Forbidden) (hf : f ≠ .mark)
      (hr' : ¬Transit.bans f (effect r)) (hu' : ¬Transit.bans f (effect u)) :
      4 ≤ ∑ j ∈ d.table.toFinset, spend f j.2 := by
    have hp := sum_le_sum_of_subset_of_nonneg (f:=fun j => spend f j.2) ht (by intros;omega)
    simp only [sum_insert (show r ∉ ({u} : Finset Entry) by simp [hn]),sum_singleton] at hp
    exact (Nat.add_le_add (spend_edit r f hf hr') (spend_edit u f hf hu')).trans hp
  cases hh : (effect u).2 with
  | zero => contradiction
  | neg_one =>
    have := (hw .left (by decide) (by simp [Transit.bans,he,hh])
      (by simp [Transit.bans,hh])).trans hd.neg
    omega
  | one =>
    have := (hw .right (by decide) (by simp [Transit.bans,he,hh])
      (by simp [Transit.bans,hh])).trans hd.pos
    omega


lemma left_wall (h : contrast d yes no t c o) (hp : c.inputPos = 0) (hc : adequate d c)
    (hn : ∀ r, found d none r → r.2.inputTape ≠ .pos) : False := by
  induction t generalizing c o with
  | zero => exact h.2 h.1
  | succ t ih =>
    have hx : inputSymbol yes c.inputPos = none := by rw [hp];rfl
    have hy : inputSymbol no c.inputPos = none := by rw [hp];rfl
    obtain ⟨r,hr⟩ := must h hx hy
    refine ih (proceed h hr hx hy) ?_ (correct_width hc _ _)
    have hh := hn r (fired hr hc)
    cases he : r.2.inputTape <;> simp [runAct,moveInput,hp,he] at hh ⊢

lemma visible_change (h : Matches sat 4 i) (ha : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : two (descAt i) a e) (hm : a.2.inputTape = .zero)
    (ht : (descAt i).tapes = 1) (hq : (descAt i).q₀ = 0)
    (hn : a.2.state = some e.1.state → e.1.state = 0) :
    (effect a).2 = .zero := by
  have hf := (switch h ha he hm).1
  have hh : a.2.state = some e.1.state := found_state hf
  by_contra h'
  have hx : (zeroTape.apply (effect a)).read = none := by
    generalize effect a = f at h' ⊢
    rcases f with ⟨_|v,m⟩ <;> cases m <;> first | exact (h' rfl).elim | rfl
  have hr : fresh (descAt i) (runAct (init (descAt i)) (some 1) a) := by
    refine ⟨hh.trans (by rw [hn hh,hq]),?_⟩
    change (applyTapes (List.replicate (descAt i).tapes zeroTape) a.2.workTapes).map Tape.read =
      (List.replicate (descAt i).tapes zeroTape).map Tape.read
    rw [ht,List.replicate_one,mono,List.map_cons,hx]
    rfl
  exact no_stay ha hm hr ⟨rfl,rfl⟩ rfl (clean_steady _ _) (gap h)

lemma single_tape (ht : d.tapes = 1) : (init d).workTapes = [zeroTape] := by
  simp [init,ht,zeroTape]

lemma closes (h : Matches sat 4 i) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hc : Tight (descAt i) a e u)
    (hb : Segment (descAt i) n c o) {r : Entry} (hr : takes (descAt i) (some 1) r)
    (hw : c.workTapes = [w.apply (effect r)]) (hs : capped w) : False := by
  have hf := (zero_reset h hz hu hb.toBefore (hb.span.trans (by decide)) hb.pos).1
  obtain ⟨hm,hm',hn⟩ := entered h hz hu hb hc.tape hc.initial hc.zero hw
  exact hn (reset_clean hs _ _ (different hc hr (hf.takes hb.width) hm') hm' hm)

theorem two_blanks (h : Matches sat 4 i) (ha : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : two (descAt i) a e) (hz : singled (descAt i) (some 0) u)
    (hu : u.2.inputTape = .pos) (hc : Tight (descAt i) a e u) : False := by
  have hw : capped zeroTape := ⟨rfl,rfl⟩
  have ht := single_tape hc.tape
  cases hm : a.2.inputTape with
  | neg_one =>
    have hh := first ha
    exact left_wall (hh.gap (by decide) h) (by simp [runAct,hm,moveInput,init]) hh.width
      (hc.left hm)
  | one =>
    apply closes h hz hu hc (simple ha hm) (ha.takes (complete _)) _ hw
    change applyTapes (init (descAt i)).workTapes a.2.workTapes = _
    rw [ht,mono]
  | zero =>
    obtain ⟨hd,hr⟩ := switch h ha he hm
    have hf := visible_change h ha he hm hc.tape hc.initial (hc.next hm)
    apply closes h hz hu hc (double ha hm hd hr) (hd.takes (first ha).width) _ (hw.next _ hf)
    change applyTapes (applyTapes (init (descAt i)).workTapes a.2.workTapes) e.2.workTapes = _
    rw [ht,mono,mono]

end QGCT.Longer.Zero
