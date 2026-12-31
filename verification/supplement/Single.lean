module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
public import QGCT.Supplement.Decoder

/-!
# One productive source for the symbol 1

A repeated initial transition can leave a trail of marks on the work tapes.
If at most one other row edits work tapes, the first such mark hides the rest.
This argument takes place directly on the universal machine.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 520
open scoped Classical BigOperators
open Finset

open scoped Classical
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (Edit Forbidden safe bans marks observed)

namespace QGCT.Longer.Single

variable {d : Desc} {a b r z : Entry} {u v : Tape} {e f : Edit}
variable {i n j t : ℕ} {x y o : List ℕ} {w : Option ℕ}

def stores (e : Edit) := marks e ∧ e.2 ≠ 0

def Side (l m : List (Option ℕ)) : Prop :=
  ∀ i, (l.drop i).headD none = (m.drop i).headD none

variable {l m : List (Option ℕ)}

theorem Side.head (h : Side l m) : l.headD none = m.headD none := h 0

theorem Side.tail (h : Side l m) : Side l.tail m.tail := by
  intro i
  cases l <;> cases m <;> simp <;> simpa using h (i+1)

theorem Side.cons (h : Side l m) {a b : Option ℕ} (he : a = b) : Side (a::l) (b::m) := by
  rintro (_|k)
  · exact he
  exact h k

theorem blank : Side [] [none] := by
  rintro (_|k) <;> simp

def Equal (u v : Tape) : Prop := Side u.left v.left ∧ Side u.right v.right

theorem Equal.read (h : Equal u v) : u.read = v.read := h.2.head

theorem Equal.write (h : Equal u v) (w : Option ℕ) : Equal (u.write w) (v.write w) :=
  ⟨h.1,h.2.tail.cons rfl⟩

theorem Equal.move (h : Equal u v) (p : SignType) : Equal (u.move p) (v.move p) := by
  cases p with
  | zero => exact h
  | one => exact ⟨h.1.cons h.read,h.2.tail⟩
  | neg_one => exact ⟨h.1.tail,h.2.cons h.1.head⟩

theorem Equal.apply (h : Equal u v) (e : Edit) : Equal (u.apply e) (v.apply e) := by
  cases e with
  | mk w p =>
    cases w with
    | none => exact h.move p
    | some w => exact (h.write w).move p

theorem Equal.first (hs : ¬ stores e) (hr : (zeroTape.apply e).read = none) :
    Equal zeroTape (zeroTape.apply e) := by
  obtain ⟨_|(_|a),p⟩ := e
  · cases p with
    | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | one => exact ⟨blank,fun _ => rfl⟩
    | neg_one => exact ⟨fun _ => rfl,blank⟩
  · cases p with
    | zero => exact ⟨fun _ => rfl,blank⟩
    | one => exact ⟨blank,fun _ => rfl⟩
    | neg_one =>
      refine ⟨fun _ => rfl,?_⟩
      change Side [] [none,none]
      rintro (_|_|k) <;> simp
  cases p with
  | zero => contradiction
  | one => exact (hs ⟨⟨a,rfl⟩,by simp⟩).elim
  | neg_one => exact (hs ⟨⟨a,rfl⟩,by simp⟩).elim

/-- The first marked cell lies just behind the head. -/
def Edge (p : SignType) (a : ℕ) (u : Tape) : Prop :=
  match p with
  | .pos => u.right = [] ∧ u.left.headD none = some a
  | .neg => u.left = [] ∧ u.read = none ∧ u.right.tail.headD none = some a
  | 0 => False

variable {p : SignType} {k : ℕ}

theorem Edge.read (h : Edge p k u) : u.read = none := by
  cases p with
  | zero => contradiction
  | one => simp [Tape.read,h.1]
  | neg_one => exact h.2.1

theorem Edge.start (he : e.1 = some (some k)) (hp : e.2 ≠ 0) :
    Edge e.2 k (zeroTape.apply e) := by
  obtain ⟨w,p⟩ := e
  change w = _ at he
  subst w
  cases p with
  | zero => exact (hp rfl).elim
  | one => exact ⟨rfl,rfl⟩
  | neg_one => exact ⟨rfl,rfl,rfl⟩

theorem Edge.more (h : Edge e.2 k u) (he : e.1 = some (some k)) :
    Edge e.2 k (u.apply e) := by
  obtain ⟨w,p⟩ := e
  change w = _ at he
  subst w
  cases p with
  | zero => contradiction
  | one => exact ⟨by simp [Tape.apply,Tape.write,Tape.move,h.1],rfl⟩
  | neg_one => exact ⟨by simp [Tape.apply,Tape.write,Tape.move,h.1],by simp [Tape.read,Tape.apply,Tape.write,Tape.move,h.1],rfl⟩

theorem Edge.back (h : Edge p k u) (hf : f.2 = -p) :
    (u.apply f).read = some k := by
  obtain ⟨w,q⟩ := f
  change q = _ at hf
  subst q
  cases p with
  | zero => contradiction
  | one => cases w <;> exact h.2
  | neg_one => cases w <;> exact h.2.2

/-- At each coordinate e is the initial edit and f is the only other
possible nontrivial edit. The second row requires the symbol w. -/
inductive Couple (e f : Edit) (w : Option ℕ) : Tape → Tape → Prop
  | same {u v : Tape} (h : Equal u v) : Couple e f w u v
  | safeAt {u v : Tape} (s : Forbidden) (he : bans s e) (hf : bans s f)
      (hu : safe s u) (hv : safe s v) (hr : u.read = v.read) : Couple e f w u v
  | edge {u v : Tape} {k : ℕ} (he : e.1 = some (some k)) (hf : f.2 = -e.2)
      (hu : Edge e.2 k u) (hv : Edge e.2 k v) : Couple e f w u v
  | locked {u v : Tape} (hw : w = none) (hn : u.read ≠ none) (hr : u.read = v.read) :
      Couple e f w u v

theorem Couple.read (h : Couple e f w u v) : u.read = v.read := by
  cases h with
  | same h => exact h.read
  | safeAt _ _ _ _ _ hr => exact hr
  | edge _ _ hu hv => exact hu.read.trans hv.read.symm
  | locked _ _ hr => exact hr

theorem Couple.left (h : Couple e f w u v) (hu : u.read = none) :
    Couple e f w (u.apply e) (v.apply e) := by
  cases h with
  | same h => exact .same (h.apply _)
  | safeAt s he hf hx hy hr =>
    obtain ⟨ha,hb⟩ := Transit.applied hx he
    obtain ⟨hc,hd⟩ := Transit.applied hy he
    exact .safeAt s he hf ha hc (by rw [hb,hd,hr])
  | edge he hf hx hy => exact .edge he hf (hx.more he) (hy.more he)
  | locked _ hn _ => exact (hn hu).elim

theorem Couple.right (h : Couple e f w u v) (hu : u.read = w) :
    Couple e f w (u.apply f) (v.apply f) := by
  cases h with
  | same h => exact .same (h.apply _)
  | safeAt s he hf hx hy hr =>
    obtain ⟨ha,hb⟩ := Transit.applied hx hf
    obtain ⟨hc,hd⟩ := Transit.applied hy hf
    exact .safeAt s he hf ha hc (by rw [hb,hd,hr])
  | edge he hf hx hy =>
    exact .locked (hu.symm.trans hx.read) (by rw [hx.back hf];simp)
      ((hx.back hf).trans (hy.back hf).symm)
  | locked hw hn _ => exact (hn (hu.trans hw)).elim

theorem Couple.start (hr : (zeroTape.apply e).read = none) :
    Couple e f w (zeroTape.apply e) ((zeroTape.apply e).apply e) := by
  by_cases hs : stores e
  · obtain ⟨⟨k,hk⟩,hp⟩ := hs
    by_cases hf : f.2 = -e.2
    · have h := Edge.start hk hp
      exact .edge hk hf h (h.more hk)
    have h : ∃ s, bans s e ∧ bans s f := by
      cases hm : e.2 with
      | zero => exact (hp hm).elim
      | one =>
        rw [hm] at hf
        exact ⟨.left,show e.2 ≠ .neg by rw [hm];decide,hf⟩
      | neg_one =>
        rw [hm] at hf
        exact ⟨.right,show e.2 ≠ .pos by rw [hm];decide,hf⟩
    obtain ⟨s,hs,hf⟩ := h
    have hz : safe s zeroTape := by cases s <;> simp [safe,zeroTape,Transit.clean]
    obtain ⟨ha,he⟩ := Transit.applied hz hs
    obtain ⟨hb,hb'⟩ := Transit.applied ha hs
    exact .safeAt s hs hf ha hb (by rw [hb',hr];exact hr.symm.trans he)
  exact .same ((Equal.first hs hr).apply e)

/-! ## Coordinate by coordinate simulation -/

def cell (xs : List Tape) (j : ℕ) := xs[j]?.getD zeroTape
def act (xs : List Edit) (j : ℕ) := xs[j]?.getD (none,0)
def want (xs : List (Option ℕ)) (j : ℕ) := xs[j]?.getD none

theorem cell_act (xs : List Tape) (es : List Edit) (j : ℕ) (hj : j < xs.length) :
    cell (applyTapes xs es) j = (cell xs j).apply (act es j) := by
  induction xs generalizing es j with
  | nil => simp at hj
  | cons u xs ih =>
    cases es with
    | nil => simp [cell,act,applyTapes,Tape.apply,Tape.move]
    | cons e es =>
      cases j with
      | zero => rfl
      | succ j => exact ih es j (Nat.lt_of_succ_lt_succ hj)

theorem read_at (xs : List Tape) (j : ℕ) :
    (cell xs j).read = want (xs.map Tape.read) j := by
  simp only [cell,want,List.getElem?_map]
  cases xs[j]? <;> rfl

theorem act_eq (es : List Edit) {P : Edit → Prop} (h : ∀ e ∈ es, P e)
    (h₀ : P (none,0)) (j : ℕ) : P (act es j) := by
  unfold act
  cases he : es[j]? with
  | none => exact h₀
  | some e => exact h e (List.mem_of_getElem? he)

theorem start_cell (d : Desc) (j : ℕ) : cell (init d).workTapes j = zeroTape := by
  by_cases h : j < d.tapes
  · simp [cell,init,h,zeroTape]
  unfold cell
  rw [List.getElem?_eq_none (by simpa [init] using Nat.le_of_not_gt h : (init d).workTapes.length ≤ j)]
  rfl

theorem start_blank (d : Desc) (j : ℕ) :
    want ((init d).workTapes.map Tape.read) j = none := by
  rw [←read_at,start_cell]
  rfl

structure Comparison (d : Desc) where
  rel : ℕ → Tape → Tape → Prop
  read : ∀ {j u v}, rel j u v → u.read = v.read
  step : ∀ {j u v r}, rel j u v → r ∈ d.table → u.read = want r.1.work j →
    rel j (u.apply (act r.2.workTapes j)) (v.apply (act r.2.workTapes j))

def full (d : Desc) : Comparison d where
  rel _ := Equal
  read := fun h => h.read
  step := fun h _ _ => h.apply _

def inert (r : Entry) := ∀ e ∈ r.2.workTapes, e = (none,0)

def Sparse (d : Desc) (a b : Entry) :=
  ∀ r ∈ d.table, r = a ∨ r = b ∨ inert r

def pair (h : Sparse d a b) (ha : a.1.work = (init d).workTapes.map Tape.read) :
    Comparison d where
  rel j := Couple (act a.2.workTapes j) (act b.2.workTapes j) (want b.1.work j)
  read := fun h => h.read
  step := by
    intro j u v r huv hr he
    rcases h r hr with h'|h'|h'
    · subst r
      exact huv.left (by rw [he,ha,start_blank])
    · subst r
      exact huv.right he
    have hz : act r.2.workTapes j = (none,0) :=
      act_eq _ (P:=fun e => e = (none,0)) h' rfl _
    rw [hz]
    exact huv

variable {P : Comparison d} {c c' : SCfg} {s : Option ℕ}

structure Link (P : Comparison d) (c c' : SCfg) : Prop where
  state : c.state = c'.state
  first : adequate d c
  second : adequate d c'
  point : ∀ j < d.tapes, P.rel j (cell c.workTapes j) (cell c'.workTapes j)

theorem Link.reads (h : Link P c c') :
    c.workTapes.map Tape.read = c'.workTapes.map Tape.read := by
  have hc : c.workTapes.length = d.tapes := h.first
  have hc' : c'.workTapes.length = d.tapes := h.second
  apply List.ext_getElem (by simp [hc,hc'])
  intro j hj hj'
  have he := P.read (h.point j (by simpa [hc] using hj))
  rw [read_at,read_at,want,want,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] at he
  exact he

theorem Link.fires (h : Link P c c') : Fourth.fires d c s r ↔ Fourth.fires d c' s r := by
  rw [Fourth.fires,Fourth.fires,h.state,h.reads]

theorem work_key (hr : fires d c s r) : r.1.work = c.workTapes.map Tape.read := by
  obtain ⟨q,_,hh,_⟩ := hr
  rw [(locate_spec hh).2]

theorem Link.next (h : Link P c c') (hr : Fourth.fires d c s r) :
    Link P (runAct c s r) (runAct c' s r) := by
  refine ⟨rfl,correct_width h.first _ _,correct_width h.second _ _,?_⟩
  intro j hj
  have hc : c.workTapes.length = d.tapes := h.first
  have hc' : c'.workTapes.length = d.tapes := h.second
  simp only [runAct, cell_act _ _ _ (show j < c.workTapes.length by omega),
    cell_act _ _ _ (show j < c'.workTapes.length by omega)]
  exact P.step (h.point j hj) (hr.takes h.first).1.1 (by rw [work_key hr,read_at])

/-- A selected first answer for a unique source. -/
structure Sole (d : Desc) (n : ℕ) (a : Entry) : Prop where
  cross : passes d n a
  chosen : locate d a.1 = some a
  only : ∀ r, takes d (some n) r → r.1 = a.1

theorem Sole.eq (h : Sole d n a) (hc : adequate d c)
    (hr : fires d c (some n) r) : r = a := by
  have he := h.only _ (hr.takes hc)
  obtain ⟨_,_,hz,_⟩ := hr
  have hm : locate d r.1 = some r := by rw [(locate_spec hz).2];exact hz
  exact Option.some.inj (hm.symm.trans (by rw [he,h.chosen]))

theorem move_right (h : Sole d 1 a) (hu : adequate d c) (hc : 1 ≤ c.inputPos)
    (hx : inputSymbol x 1 = some 1) (hr : fires d c (inputSymbol x c.inputPos) r) :
    1 ≤ (runAct c (inputSymbol x c.inputPos) r).inputPos := by
  by_cases he : c.inputPos = 1
  · rw [he,hx] at hr
    rw [runAct,h.eq hu hr,h.cross.2.1,he,hx]
    exact Nat.le_succ 1
  simp only [runAct]
  cases r.2.inputTape <;> simp [moveInput] <;> first | omega | split <;> omega

theorem move_offset (p : ℕ) (hp : 0 < p) (s : Option ℕ) (q : SignType) :
    moveInput (p+1) s q = moveInput p s q + 1 := by
  cases q <;> simp [moveInput,show p ≠ 0 by omega] <;> first | omega | split <;> omega

theorem observe_later (h : observed d x t c o) {t' : ℕ} (ht : t ≤ t') :
    observed d x t' c o := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hn : ((stepOut d x)^[t] (c,o)).1.state = none :=
    Option.isNone_iff_eq_none.mp (congrArg Prod.snd h)
  rw [observed,Nat.add_comm,Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none hn _) n]
  exact h

theorem Link.transfer (h : Link P c c') (ha : Sole d 1 a)
    (hx : inputSymbol x 1 = some 1) (hp : 1 ≤ c.inputPos) (hp' : c'.inputPos = c.inputPos+1)
    (n : ℕ) (ho : observed d x t c o) : observed d (n::x) t c' o := by
  induction t generalizing c c' o with
  | zero =>
    change (o,c.state.isNone) = ([1],true) at ho
    rw [h.state] at ho
    exact ho
  | succ t ih =>
    have he : inputSymbol (n::x) c'.inputPos = inputSymbol x c.inputPos := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
      simp only [hp',hk,inputSymbol,show 1+k ≠ 0 by omega,show 1+k+1 ≠ 0 by omega,
        ite_false,show 1+k+1-1=k+1 by omega,show 1+k-1=k by omega,List.drop_succ_cons]
    by_cases hz : ∃ r, Fourth.fires d c (inputSymbol x c.inputPos) r
    · obtain ⟨r,hr⟩ := hz
      apply ((h.fires.mp hr).next he).mpr
      apply ih (h.next hr) (move_right ha h.first hp hx hr) _ ((hr.next rfl).mp ho)
      simp only [runAct,hp']
      exact move_offset _ hp _ _
    have hm : ¬ ∃ r, Fourth.fires d c' (inputSymbol x c.inputPos) r := by
      rintro ⟨r,hr⟩
      exact hz ⟨r,h.fires.mpr hr⟩
    exact (Fourth.silent hm he).mpr ((Fourth.silent hz rfl).mp ho)

/-- The first input step returns the state and all visible symbols to
their initial values. Tape history may still differ. -/
structure Reset (d : Desc) (n : ℕ) (a : Entry) : Prop where
  rule : fires d (init d) (some n) a
  right : a.2.inputTape = .pos
  returns : fresh d (runAct (init d) (some n) a)
  quiet : a.2.output = none

theorem Reset.pos (h : Reset d n a) (c : SCfg) :
    (runAct c (some n) a).inputPos = c.inputPos+1 := by
  simp [runAct,h.right,moveInput]

theorem Reset.read (h : Reset d n a) (j : ℕ) (hj : j < d.tapes) :
    (zeroTape.apply (act a.2.workTapes j)).read = none := by
  have hx := congrArg (fun l => want l j) h.returns.2
  rw [←read_at,start_blank] at hx
  simp only [runAct,cell_act _ _ _ (by simpa [init] using hj :
    j < (init d).workTapes.length),start_cell] at hx
  exact hx

theorem Reset.full_link (h : Reset d n a)
    (hn : ∀ e ∈ a.2.workTapes, ¬ stores e) :
    Link (full d) (init d) (runAct (init d) (some n) a) := by
  refine ⟨h.returns.1.symm,complete _,correct_width (complete _) _ _,?_⟩
  intro j hj
  simp only [runAct,cell_act _ _ _ (by simpa [init] using hj :
    j < (init d).workTapes.length),start_cell]
  exact Equal.first (act_eq _ (P:=fun e => ¬stores e) hn (fun he => he.2 rfl) _) (h.read j hj)

theorem Reset.pair_link (h : Reset d n a) (hs : Sparse d a b) :
    Link (pair hs (work_key h.rule)) (runAct (init d) (some n) a)
      (runAct (runAct (init d) (some n) a) (some n) a) := by
  refine ⟨rfl,correct_width (complete _) _ _,correct_width (correct_width (complete _) _ _) _ _,?_⟩
  intro j hj
  have he : j < (init d).workTapes.length := by simpa [init] using hj
  have he' : j < (applyTapes (init d).workTapes a.2.workTapes).length := by
    rwa [Transit.count]
  simp only [runAct,cell_act _ _ _ he',cell_act _ _ _ he,start_cell]
  exact Couple.start (h.read j hj)

theorem Reset.insert (h : Reset d n b) (ha : Sole d 1 a)
    (hn : ∀ e ∈ b.2.workTapes, ¬ stores e) (hx : inputSymbol x 1 = some 1)
    (hy : Accepts d x t) : Accepts d (n::x) (t+1) := by
  change observed d (n::x) (t+1) (init d) []
  apply (h.rule.next (by rfl : inputSymbol (n::x) (init d).inputPos = some n)).mpr
  rw [h.quiet]
  exact (h.full_link hn).transfer ha hx (le_refl 1) (h.pos _) n hy

/-- Even a tape mark cannot distinguish the two prefixes if all other
work operations come from just one fixed entry. -/
theorem Reset.duplicate (h : Reset d 1 a) (ha : Sole d 1 a) (hs : Sparse d a b)
    (hx : inputSymbol x 1 = some 1) (hy : Accepts d x (t+1)) :
    Accepts d (1::x) (t+2) := by
  let c := runAct (init d) (some 1) a
  have h₁ : inputSymbol (1::x) c.inputPos = some 1 := by
    unfold c
    rw [h.pos]
    exact hx
  have he := (h.rule.next (t:=t) (o:=[]) (by exact hx :
    inputSymbol x (init d).inputPos = some 1)).mp hy
  change observed d (1::x) (t+2) (init d) []
  apply (h.rule.next (by rfl : inputSymbol (1::x) (init d).inputPos = some 1)).mpr
  apply ((h.rule.again h.returns).next h₁).mpr
  have hh := (h.pair_link hs).transfer ha hx (by rw [h.pos];omega) (h.pos _) 1 he
  simpa only [h.quiet,Option.toList_none,List.append_nil] using hh

theorem command (hy : observed d x (t+1) c o) (hn : ¬ observed d y (t+1) c o)
    (hx : inputSymbol x c.inputPos = s) (hy' : inputSymbol y c.inputPos = s) :
    ∃ r, fires d c s r := by
  by_contra hh
  exact hn ((Fourth.silent hh hy').mpr ((Fourth.silent hh hx).mp hy))

theorem initial_rule (hf : fresh d c) (hr : fires d c s r) : fires d (init d) s r := by
  obtain ⟨q,hq,hh,hl⟩ := hr
  exact ⟨q,hf.1.symm.trans hq,by rw [←hf.2];exact hh,hl⟩

theorem reset (h : Sole d n a) (hc : adequate d c) (hf : fresh d c)
    (hy : observed d x (t+2) c []) (hn : ¬ observed d y (t+2) c [])
    (h₀ : inputSymbol x c.inputPos = some n) (h₁ : inputSymbol y c.inputPos = some n)
    (h₂ : inputSymbol x (c.inputPos+1) = some n)
    (h₃ : inputSymbol y (c.inputPos+1) = some n) : Reset d n a := by
  obtain ⟨r,hr⟩ := command hy hn h₀ h₁
  have he : r = a := h.eq hc hr
  subst r
  have ha := initial_rule hf hr
  have hp : (runAct c (some n) a).inputPos = c.inputPos+1 := by
    simp [runAct,h.cross.2.1,moveInput]
  have hh := (hr.next h₀).mp hy
  have hm := mt (hr.next (o:=[]) (t:=t+1) h₁).mpr hn
  rw [←hp] at h₂ h₃
  obtain ⟨r,hr⟩ := command hh hm h₂ h₃
  have he := h.eq (correct_width hc _ _) hr
  subst r
  have hc' := erase_history (hr.place ha rfl)
  refine ⟨ha,h.cross.2.1,hc',?_⟩
  have hlen := Fourth.limit ((hr.next h₂).mp hh)
  cases ho : a.2.output with
  | none => rfl
  | some j => simp [ho] at hlen

theorem first_reset (h : Sole d 1 a) (ht : First.Test d 1 (t+2)) : Reset d 1 a :=
  reset h (complete _) ⟨rfl,rfl⟩ ht.1 ht.2 rfl rfl rfl rfl

theorem second_reset (ha : Reset d 1 a) (h : Sole d 0 b)
    (hy : Accepts d [1,0,0,1,0] (t+3)) (hn : ¬ Accepts d [1,0,0,0,0] (t+3)) :
    Reset d 0 b := by
  have hy' := (ha.rule.next (o:=[]) (t:=t+2)
    (by rfl : inputSymbol [1,0,0,1,0] (init d).inputPos = some 1)).mp hy
  have hn' := mt (ha.rule.next (o:=[]) (t:=t+2)
    (by rfl : inputSymbol [1,0,0,0,0] (init d).inputPos = some 1)).mpr hn
  rw [ha.quiet] at hy' hn'
  apply reset h (correct_width (complete _) _ _) ha.returns hy' hn' <;>
    rw [ha.pos] <;> rfl

/-- There are two genuinely different productive keys for s. -/
def Distinct (d : Desc) (s : Option ℕ) :=
  ∃ u v, takes d s u ∧ takes d s v ∧ u.1 ≠ v.1

theorem single_key (hn : ¬ Distinct d s) (ha : takes d s a) (hr : takes d s r) :
    a.1 = r.1 := by_contra fun ne => hn ⟨a,r,ha,hr,ne⟩

theorem blank_emits (hd : ¬ Distinct d none) (ha : fires d (init d) none b)
    (hc : adequate d c) (hs : observed d [] t c []) : b.2.output = some 1 := by
  induction t generalizing c with
  | zero => cases hs
  | succ t ih =>
    by_cases he : ∃ e, fires d c none e
    · obtain ⟨e,he⟩ := he
      have hu := ha.again (he.place ha (single_key hd (he.takes hc) (ha.takes (complete _))))
      have hh := (hu.next (empty_at _)).mp hs
      cases ho : b.2.output with
      | none =>
        rw [ho] at hh
        exact ho.symm.trans (ih (correct_width hc none b) hh)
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
        exact congrArg some (hw _ _ [] hh)
    have hn := (Fourth.silent he (empty_at _)).mp hs
    contradiction

theorem blank_escape (hd : ¬ Distinct d none) (ha : fires d (init d) none b)
    (hs : Accepts d [] (t+2)) :
    b.2.output = some 1 ∧ ¬fresh d (runAct (init d) none b) := by
  have ho := blank_emits hd ha (complete _) (t:=t+2) hs
  refine ⟨ho,fun hf => ?_⟩
  have h₁ := (ha.next (o:=[]) (t:=t+1) (empty_at _)).mp hs
  have h₂ := ((ha.again hf).next (empty_at _)).mp h₁
  have := Fourth.limit h₂
  simp [ho] at this

theorem stranded (hd : ¬ Distinct d none) (ha : Sole d 1 a) (he : Reset d 1 a)
    (hb : fires d (init d) none b) (hc : adequate d c)
    (hf : ¬fresh d c) : ¬∃ r, fires d c (inputSymbol [1] c.inputPos) r := by
  rintro ⟨r,h⟩
  have hh (p : ℕ) : inputSymbol [1] p = none ∨ inputSymbol [1] p = some 1 := by
    match p with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | k+2 => exact .inl (by simp [inputSymbol,List.drop_eq_nil_of_le])
  rcases hh c.inputPos with hx|hx <;> rw [hx] at h
  · exact hf (h.place hb (single_key hd (h.takes hc) (hb.takes (complete _))))
  exact hf (h.place he.rule (ha.only _ (h.takes hc)))

theorem two_blanks (ha : Sole d 1 a) (he : Reset d 1 a)
    (hb : Accepts d [] (t+2)) (hn : ¬Accepts d [1] (n+3)) : Distinct d none := by
  by_contra hd
  obtain ⟨b,hr⟩ := Fourth.initial hb
  change fires d (init d) none b at hr
  obtain ⟨ho,hf⟩ := blank_escape hd hr hb
  let u := runAct (init d) (some 1) a
  have hx : inputSymbol [1] u.inputPos = none := by
    unfold u
    rw [he.pos]
    rfl
  have hc := correct_width (correct_width (complete d) (some 1) a) none b
  have hu := stranded hd ha he hr hc (fun h => hf (erase_history h))
  apply hn
  apply (he.rule.next (t:=n+2) (o:=[]) (by rfl : inputSymbol [1] (init d).inputPos = some 1)).mpr
  apply ((hr.again he.returns).next hx).mpr
  exact (Fourth.silent hu rfl).mpr (by simp [ho,he.quiet])

/-! ## Price of distinguishing an extra initial cell -/

theorem stores_cost (h : stores e) : TapePrice.cost e = 6 := by
  obtain ⟨⟨j,he⟩,hp⟩ := h
  simp [TapePrice.cost,he,hp]

theorem expense_le {r : Entry} (h : e ∈ r.2.workTapes) :
    TapePrice.cost e ≤ TapePrice.expense r.2 :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨e,h,rfl⟩)

theorem positive (h : ¬ inert r) : 2 ≤ TapePrice.expense r.2 := by
  unfold inert at h
  push Not at h
  obtain ⟨e,he,hne⟩ := h
  refine le_trans ?_ (expense_le he)
  rw [TapePrice.cost]
  split_ifs <;> first | omega | exact (hne (Prod.ext (by assumption) (by assumption))).elim

theorem Reset.six (h : Reset d n b) (ha : Sole d 1 a)
    (hx : inputSymbol x 1 = some 1) (hy : Accepts d x t)
    (hn : ¬Accepts d (n::x) (t+1)) : 6 ≤ TapePrice.expense b.2 := by
  by_contra! hh
  apply hn
  exact h.insert ha (fun e he hs => hh.not_ge
    ((stores_cost hs).ge.trans (expense_le he))) hx hy

open Finset in
theorem pay (ha : a ∈ d.table) (hb : b ∈ d.table) (hr : r ∈ d.table)
    (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b) :
    TapePrice.expense a.2 + TapePrice.expense b.2 + TapePrice.expense r.2 ≤
      TapePrice.work d := by
  have h : ({r,a,b} : Finset Entry) ⊆ d.table.toFinset :=
    by simp [Finset.subset_iff,hr,ha,hb]
  rw [add_comm]
  simpa [hab,hra,hrb,TapePrice.work] using
    sum_le_sum_of_subset_of_nonneg (f:=fun r : Entry => TapePrice.expense r.2) h
      (by intros;omega)

theorem sparse (ha : a ∈ d.table) (hb : b ∈ d.table) (hab : a ≠ b)
    (hs : TapePrice.work d < TapePrice.expense a.2 + TapePrice.expense b.2 + 2) :
    Sparse d a b := by
  intro r hr
  by_contra! hn
  have hh := pay ha hb hr hab hn.1 hn.2.1
  have := positive hn.2.2
  omega

theorem sparse_of_nine (ha : a ∈ d.table) (he : 6 ≤ TapePrice.expense a.2)
    (hs : TapePrice.work d ≤ 9) : ∃ b, Sparse d a b := by
  by_cases hh : ∃ b ∈ d.table, b ≠ a ∧ ¬ inert b
  · obtain ⟨b,hb,ne,hn⟩ := hh
    have := positive hn
    exact ⟨b,sparse ha hb ne.symm (by omega)⟩
  refine ⟨a,fun r hr => ?_⟩
  by_cases he : r = a
  · exact .inl he
  exact .inr (.inr (by_contra fun hn => hh ⟨r,hr,he,hn⟩))

/-- Any sole 1 response must pay for at least three distinct work-editing
rows in order to distinguish 100 from 1100. -/
theorem many_edits (ha : Sole d 1 a) (he : Reset d 1 a)
    (hy : Accepts d [1,0,0] (t+1)) (hn : ¬Accepts d [1,1,0,0] (t+2)) :
    6 ≤ TapePrice.expense a.2 ∧ 10 ≤ TapePrice.work d ∧
      ∀ b, ¬ Sparse d a b := by
  have h₆ := he.six ha rfl hy hn
  have hm (b : Entry) (hs : Sparse d a b) : False := hn (he.duplicate ha hs rfl hy)
  refine ⟨h₆,?_,hm⟩
  by_contra! hh
  obtain ⟨b,hb⟩ := sparse_of_nine ha.cross.1.1.1 h₆ (by omega)
  exact hm b hb

theorem both_expensive (ha : Sole d 1 a) (he : Reset d 1 a)
    (hb : Sole d 0 b) (hf : Reset d 0 b)
    (hy : Accepts d [1,0,0] (t+1)) (hn : ¬Accepts d [1,1,0,0] (t+2))
    (hy' : Accepts d [1,1] n) (hn' : ¬Accepts d [0,1,1] (n+1)) :
    14 ≤ TapePrice.work d := by
  obtain ⟨h₆,_,hm⟩ := many_edits ha he hy hn
  have h₆' := hf.six ha rfl hy' hn'
  by_contra! hh
  apply hm b
  exact sparse ha.cross.1.1.1 hb.cross.1.1.1 (ha.cross.1.ne hb.cross.1 (by decide)) (by omega)

theorem strict_clock (hi : 1 ≤ i) (n : ℕ) :
    Ladner.clock i n + 1 ≤ Ladner.clock i (n+1) :=
  Nat.pow_lt_pow_left (by omega : 2*n+2 < 2*(n+1)+2) (by omega)

theorem clock_low (hi : 2 ≤ i) (n : ℕ) :
    4 ≤ Ladner.clock i n :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ 2*n+2) 2).trans (Nat.pow_le_pow_right (by omega) hi)

theorem delay {x : List ℕ} (hi : 1 ≤ i) (n : ℕ)
    (hn : ¬Accepts d x (Ladner.clock i (n+1))) :
    ¬Accepts d x (Ladner.clock i n + 1) :=
  fun h => hn (observe_later (d:=d) (x:=x) (c:=init d) (o:=[]) h (strict_clock hi n))

theorem yes5 : [true,false,false,true,false] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil]
  rfl

theorem no5 : [true,false,false,false,false] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil] at h
  simp [Logic.PL.CNF.eval,Logic.PL.Clause.eval] at h

theorem branch (h : Matches sat 5 i) (hi : i+1 < 2^493)
    (hd : ¬ Transit.limited (descAt i)) (ha : Sole (descAt i) 1 a)
    (hb : passes (descAt i) 0 b) (hc : locate (descAt i) b.1 = some b) : False := by
  have h4 := restrict sat 5 h (by decide : 4 ≤ 5)
  have hp : 2 ≤ i := by
    have := first_gap (restrict sat 5 h (by decide : 2 ≤ 5))
    have := Ladner.length_word_lt i
    omega
  have hs : 1 ≤ i := by omega
  have h₀ : Accepts (descAt i) [] (Ladner.clock i 0) :=
    (matched h (w:=[]) (by decide)).mpr nil_yes
  have h₁ : ¬ Accepts (descAt i) [1] (Ladner.clock i 1) :=
    mt (matched h (w:=[true]) (by decide)).mp (one_no true)
  have h₃ : Accepts (descAt i) [1,0,0] (Ladner.clock i 3) :=
    (matched h (w:=[true,false,false]) (by decide)).mpr (Fourth.three false false)
  have hn : ¬Accepts (descAt i) [1,1,0,0] (Ladner.clock i 3+1) :=
    delay hs 3 (mt (matched h (w:=[true,true,false,false]) (by decide)).mp (four_no true))
  have ht : First.Test (descAt i) 1 (Ladner.clock i 4) := First.through_four h4 true
  obtain ⟨t₀,he₀⟩ : ∃ t, Ladner.clock i 0 = t+2 :=
    ⟨_,(Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans (clock_low hp 0))).symm⟩
  obtain ⟨t₁,he₁⟩ : ∃ t, Ladner.clock i 1 = t+3 :=
    ⟨_,(Nat.sub_add_cancel ((by decide : 3 ≤ 4).trans (clock_low hp 1))).symm⟩
  obtain ⟨t₃,he₃⟩ : ∃ t, Ladner.clock i 3 = t+1 :=
    ⟨_,(Nat.sub_add_cancel ((by decide : 1 ≤ 4).trans (clock_low hp 3))).symm⟩
  obtain ⟨t₄,he₄⟩ : ∃ t, Ladner.clock i 4 = t+2 :=
    ⟨_,(Nat.sub_add_cancel ((by decide : 2 ≤ 4).trans (clock_low hp 4))).symm⟩
  rw [he₀] at h₀
  rw [he₁] at h₁
  rw [he₃] at h₃ hn
  rw [he₄] at ht
  have he := first_reset ha ht
  have hh := two_blanks ha he h₀ h₁
  by_cases hz : Distinct (descAt i) (some 0)
  · exact (Nat.not_le.mpr (show 9 < 10 by decide))
      ((many_edits ha he h₃ hn).2.1.trans (TapePrice.nine h4 hi hd hh hz))
  have hu : Sole (descAt i) 0 b := ⟨hb,hc,fun r hr => single_key hz hr hb.1⟩
  have h₅ : Accepts (descAt i) [1,0,0,1,0] (Ladner.clock i 5) :=
    (matched h (w:=[true,false,false,true,false]) (by decide)).mpr yes5
  have hn₅ : ¬Accepts (descAt i) [1,0,0,0,0] (Ladner.clock i 5) :=
    mt (matched h (w:=[true,false,false,false,false]) (by decide)).mp no5
  obtain ⟨t₅,he₅⟩ : ∃ t, Ladner.clock i 5 = t+3 :=
    ⟨_,(Nat.sub_add_cancel ((by decide : 3 ≤ 4).trans (clock_low hp 5))).symm⟩
  rw [he₅] at h₅ hn₅
  have hf := second_reset he hu h₅ hn₅
  have h₂ : Accepts (descAt i) [1,1] (Ladner.clock i 2) :=
    (matched h (w:=[true,true]) (by decide)).mpr (pair_yes true)
  have hn₂ : ¬Accepts (descAt i) [0,1,1] (Ladner.clock i 2+1) :=
    delay hs 2 (mt (matched h (w:=[false,true,true]) (by decide)).mp (starts_false _))
  exact (Nat.not_le.mpr (show 13 < 14 by decide))
    ((both_expensive ha he hu hf h₃ hn h₂ hn₂).trans (TapePrice.thirteen h4 hi hd hh))

end QGCT.Longer.Single

namespace QGCT.Longer

theorem single {i : ℕ} (h : Matches sat 5 i) (hi : i+1 < 2^493)
    (hd : ¬ Transit.limited (descAt i))
    (ho : ∃ a, passes (descAt i) 1 a ∧ locate (descAt i) a.1 = some a ∧
      ∀ r, takes (descAt i) (some 1) r → r.1 = a.1)
    (hz : ∃ b, passes (descAt i) 0 b ∧ locate (descAt i) b.1 = some b) : False := by
  obtain ⟨a,ha,hc,hs⟩ := ho
  obtain ⟨b,hb,he⟩ := hz
  exact Single.branch h hi hd ⟨ha,hc,hs⟩ hb he

end QGCT.Longer
