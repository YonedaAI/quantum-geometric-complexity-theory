module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Distinguishing supports of the finite table on small inputs

The projected reader from Transit is exact when the machine is limited.
We retain the list of emitted symbols to count repeated productive steps.
A finite winning trace can be shortened again using the original reader.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 500
open scoped Classical
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (limited visible reader pack flag State)

namespace QGCT.FixedWidth

variable {d : Desc} {x y z o : List ℕ} {r a : Entry} {p b m i t : ℕ}

/-- Only the first matching row can act. Require a continuing transition,
so entries that halt while printing are also excluded from this count. -/
def Effective (d : Desc) (b : ℕ) (r : Entry) : Prop :=
  locate d r.1 = some r ∧ r.1.work.length = d.tapes ∧
    r.1.input = some b ∧ r.2.state ≠ none

def Moving (d : Desc) (b : ℕ) (r : Entry) : Prop :=
  Effective d b r ∧ r.2.inputTape ≠ 0

theorem Effective.takes (h : Effective d b r) : Fourth.takes d (some b) r :=
  ⟨⟨(locate_spec h.1).1, h.2.2.1, .inl h.2.2.2⟩, h.2.1⟩

theorem Effective.unique (ha : Effective d b a) (hr : Effective d b r) (he : a.1 = r.1) :
    a = r := Option.some.inj (ha.1.symm.trans (by rw [he, hr.1]))

abbrev View := Option ℕ × List (Option ℕ)

def view₀ (d : Desc) : View := ((init d).state, (init d).workTapes.map Tape.read)

def lookup (d : Desc) (v : View) (s : Option ℕ) : Option Entry :=
  v.1.bind fun q => locate d ⟨q, s, v.2⟩

def target (r : Entry) : View := (r.2.state, visible r.1.work r.2.workTapes)

def encode (d : Desc) (v : View) (o : List ℕ) : State d :=
  (pack d v.1 v.2, flag o)

variable {v : View} {s : Option ℕ}

theorem lookup_spec (h : lookup d v s = some r) :
    locate d r.1 = some r ∧ r.1.work = v.2 ∧ r.1.input = s := by
  obtain ⟨q,hq,hr⟩ := Option.bind_eq_some_iff.mp h
  have hk := (locate_spec hr).2
  rw [hk]
  exact ⟨hr,rfl,rfl⟩

theorem effective (h : lookup d v (some b) = some r)
    (hw : v.2.length = d.tapes) (hl : r.2.state ≠ none) : Effective d b r := by
  obtain ⟨hm,he,hs⟩ := lookup_spec h
  exact ⟨hm,by rw [he, hw],hs,hl⟩

theorem width (h : lookup d v s = some r) (hw : v.2.length = d.tapes) :
    (target r).2.length = d.tapes := by
  have hl (w : List (Option ℕ)) (u : List Transit.Edit) :
      (visible w u).length = w.length := by
    induction w generalizing u with
    | nil => rfl
    | cons x w ih => cases u <;> simp [visible,ih]
  simp only [target,hl,(lookup_spec h).2.1,hw]

/-- A successful finite trace in visible coordinates. Halting without a
matching key is included, even after an explicitly halting transition. -/
inductive Win (d : Desc) (x : List ℕ) : View → ℕ → List ℕ → Prop
  | stop {v : View} {p : ℕ} (h : lookup d v (inputSymbol x p) = none) : Win d x v p [1]
  | step {v : View} {p : ℕ} {o : List ℕ} {r : Entry} (h : lookup d v (inputSymbol x p) = some r)
      (tail : Win d x (target r) (moveInput p (inputSymbol x p) r.2.inputTape)
        (o ++ r.2.output.toList)) : Win d x v p o

def Wins (d : Desc) (x : List ℕ) := Win d x (view₀ d) 1 []

theorem Win.limit (h : Win d x v p o) : o.length ≤ 1 := by
  induction h with
  | stop => simp
  | step _ _ ih => simp only [List.length_append] at ih; omega

theorem Win.dead (hv : v.1 = none) : Win d x v p o ↔ o = [1] := by
  have h : lookup d v (inputSymbol x p) = none := by simp [lookup,hv]
  constructor
  · intro hh
    cases hh with
    | stop => rfl
    | step he _ => rw [he] at h; contradiction
  rintro rfl
  exact .stop h

theorem Win.next (h : lookup d v (inputSymbol x p) = some r) :
    Win d x v p o ↔ Win d x (target r) (moveInput p (inputSymbol x p) r.2.inputTape)
      (o ++ r.2.output.toList) := by
  refine ⟨fun hh => ?_, Win.step h⟩
  cases hh with
  | stop he => rw [he] at h; contradiction
  | step he tail =>
    cases Option.some.inj (he.symm.trans h)
    exact tail

theorem advance (h : lookup d v (inputSymbol x p) = some r) :
    (reader d).next x (encode d v o) p =
      (encode d (target r) (o ++ r.2.output.toList), moveInput p (inputSymbol x p) r.2.inputTape) := by
  have he := (lookup_spec h).2.1
  obtain ⟨q,hq,hr⟩ := Option.bind_eq_some_iff.mp h
  simp only [Transit.Reader.next,reader,encode,hq,Transit.value,hr,Transit.react,
    target,he,Transit.record_eq]

theorem missed (h : lookup d v (inputSymbol x p) = none) :
    (reader d).next x (encode d v o) p = ((none,flag o),p) := by
  cases hq : v.1 with
  | none => simp [Transit.Reader.next, reader, encode, hq, pack, Transit.update]
  | some q =>
    simp only [lookup,hq,Option.bind_some] at h
    simp only [Transit.Reader.next,reader,encode,hq,Transit.value,h,Transit.react]

theorem Win.run (h : Win d x v p o) :
    ∃ t, (reader d).run x t (encode d v o) p = true := by
  induction h with
  | stop he =>
    refine ⟨1,?_⟩
    rw [Transit.Reader.run,missed he]
    simp [Transit.Reader.run,reader,flag]
  | step he _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1,?_⟩
    rw [Transit.Reader.run,advance he]
    rw [Bool.or_eq_true]
    exact .inr ht

theorem halted : (reader d).run x t (none,flag o) p = true ↔ o = [1] := by
  induction t with
  | zero => simp [Transit.Reader.run,reader,flag]
  | succ t ih =>
    rw [Transit.Reader.run,Bool.or_eq_true]
    change (reader d).test (none,flag o) = true ∨
      (reader d).run x t (none,flag o) p = true ↔ _
    rw [ih]
    simp [reader,flag]

theorem successful (h : (reader d).run x t (encode d v o) p = true) : Win d x v p o := by
  have stop (v : View) (p : ℕ) (o : List ℕ)
      (he : (reader d).test (encode d v o) = true) : Win d x v p o := by
    cases hq : v.1 with
    | none =>
      apply (Win.dead hq).mpr
      simpa [reader,encode,hq,pack,flag] using he
    | some q => simp [reader,encode,hq,pack] at he
  induction t generalizing v p o with
  | zero => exact stop _ _ _ h
  | succ t ih =>
    rw [Transit.Reader.run,Bool.or_eq_true] at h
    rcases h with hh|hh
    · exact stop _ _ _ hh
    cases he : lookup d v (inputSymbol x p) with
    | none =>
      rw [missed he] at hh
      obtain rfl := halted.mp hh
      exact .stop he
    | some r =>
      rw [advance he] at hh
      exact .step he (ih hh)

theorem wins_iff (hd : limited d) (ht : Fintype.card (State d) * (x.length+2) ≤ t) :
    Wins d x ↔ Accepts d x t := by
  rw [← Transit.simulate_exact hd]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := Win.run h
    exact (reader d).shorten (Transit.safe_clock _ _) (by simp) ht hs
  exact fun h => successful (d:=d) (x:=x) (v:=view₀ d) (o:=[]) (p:=1) h

/-- Only a continuing left step can cross a wall. -/
def Wall (d : Desc) (b : ℕ) : Prop :=
  ∀ r, Effective d b r → r.2.inputTape ≠ .neg

theorem move_shift {s : Option ℕ} (u : SignType) {k : ℕ} (hp : 0 < p) :
    moveInput (p+k) s u = moveInput p s u + k := by
  cases u <;> simp [moveInput, show p ≠ 0 by omega] <;>
    first | omega | split <;> omega

/-- Inserting k cells before a wall has no effect on a successful suffix. -/
theorem Win.shift {k : ℕ} (h : Win d x v p o) (hw : v.2.length = d.tapes)
    (hm : 0 < m) (hp : m ≤ p) (hb : inputSymbol x m = some b) (ha : Wall d b)
    (agree : ∀ j ≥ m, inputSymbol x j = inputSymbol y (j+k)) :
    Win d y v (p+k) o := by
  induction h with
  | @stop v p loc => exact .stop (by rw [← agree p hp, loc])
  | @step v p o r loc tail ih =>
    apply Win.step (r:=r) (by rw [← agree p hp, loc])
    rw [← agree p hp, move_shift _ (by omega)]
    by_cases hr : r.2.state = none
    · have hd : (target r).1 = none := hr
      exact (Win.dead hd).mpr ((Win.dead hd).mp tail)
    apply ih (width loc hw)
    cases hs : r.2.inputTape with
    | zero => exact hp
    | one => simp only [moveInput]; split <;> omega
    | neg_one =>
      have hn : m ≠ p := by
        rintro rfl
        exact ha r (effective (by rw [hb] at loc; exact loc) hw hr) hs
      simp only [moveInput]
      omega

theorem Win.advance (loc : lookup d v (some b) = some r)
    (hp : r.2.inputTape = .pos) (hs : inputSymbol x p = some b) :
    Win d x v p o ↔ Win d x (target r) (p+1) (o ++ r.2.output.toList) := by
  rw [Win.next (r:=r) (by rw [hs,loc]),hp,hs]
  simp [moveInput]

def Together (x y : List ℕ) (m : ℕ) : Prop :=
  ∀ j ≤ m, inputSymbol x j = inputSymbol y j

theorem Together.refl (x : List ℕ) (m : ℕ) : Together x x m := fun _ _ => rfl

theorem Win.continueAt (hx : Win d x v p o) (hy : ¬Win d y v p o)
    (hs : inputSymbol x p = inputSymbol y p) :
    ∃ r, lookup d v (inputSymbol x p) = some r ∧ r.2.state ≠ none := by
  cases hx with
  | stop loc => exact (hy (.stop (by rw [←hs, loc]))).elim
  | @step _ _ _ r loc tail =>
    refine ⟨r,loc,fun hn => ?_⟩
    apply hy
    apply Win.step (r:=r) (by rw [←hs, loc])
    have hd : (target r).1 = none := hn
    exact (Win.dead hd).mpr ((Win.dead hd).mp tail)

/-- When the outcome depends on a cell past m, record the first crossing
at m. The trace to that point is independent of every later input cell. -/
theorem crossing (hx : Win d x v p o) (hy : ¬Win d y v p o)
    (hw : v.2.length = d.tapes) (hp : p ≤ m) (hb : inputSymbol x m = some b)
    (hxy : Together x y m) :
    ∃ r a, Effective d b r ∧ r.2.inputTape = .pos ∧
      ∀ z, Together x z m → (Win d z v p o ↔
        Win d z (target r) (m+1) ((o ++ a) ++ r.2.output.toList)) := by
  induction hx with
  | @stop v p loc => exact (hy (.stop (by rw [←hxy p hp,loc]))).elim
  | @step v p o r loc tail ih =>
    have ht : ¬ Win d y (target r) (moveInput p (inputSymbol x p) r.2.inputTape)
        (o ++ r.2.output.toList) := by
      intro h
      apply hy
      apply Win.step (r:=r) (by rw [←hxy p hp,loc])
      rwa [← hxy p hp]
    by_cases h : p = m ∧ r.2.inputTape = .pos
    · obtain ⟨rfl,hr⟩ := h
      have live : r.2.state ≠ none := by
        intro hn
        have hd : (target r).1 = none := hn
        exact ht ((Win.dead hd).mpr ((Win.dead hd).mp tail))
      rw [hb] at loc
      refine ⟨r,[],effective loc hw live,hr,fun z hz => ?_⟩
      rw [List.append_nil]
      exact Win.advance loc hr ((hz p le_rfl).symm.trans hb)
    have hs : moveInput p (inputSymbol x p) r.2.inputTape ≤ m := by
      cases he : r.2.inputTape with
      | zero => exact hp
      | neg_one => simp only [moveInput]; omega
      | one =>
        have hn : p ≠ m := fun hh => h ⟨hh,he⟩
        simp only [moveInput]; split <;> omega
    obtain ⟨u,a,hu,hm,he⟩ := ih ht (width loc hw) hs
    refine ⟨u,r.2.output.toList ++ a,hu,hm,fun z hz => ?_⟩
    rw [Win.next (r:=r) (by rw [←hz p hp,loc]),←hz p hp]
    simpa only [List.append_assoc] using he z hz

theorem initial_width (d : Desc) : (view₀ d).2.length = d.tapes := by
  simp [view₀,init]

theorem Effective.width (h : Effective d b r) : (target r).2.length = d.tapes := by
  let v : View := (some r.1.state,r.1.work)
  have hh : lookup d v r.1.input = some r := h.1
  exact FixedWidth.width hh h.2.1

/-- The same key cannot cross consecutive copies of b in a distinguishing
test when one more copy flips a positive test to a negative one. -/
theorem two_effective {w : List ℕ} (hx : Wins d x) (hy : ¬Wins d y)
    (hz : Wins d z) (hw : ¬Wins d w) (hm : 1 ≤ m)
    (hb : inputSymbol x m = some b) (hb' : inputSymbol x (m+1) = some b)
    (hxy : Together x y (m+1)) (hxz : Together x z (m+1)) (hxw : Together x w (m+1))
    (hs : ∀ j ≥ m+1, inputSymbol z j = inputSymbol w (j+1)) :
    ∃ a r, Effective d b a ∧ Effective d b r ∧ a.1 ≠ r.1 := by
  obtain ⟨a,u,ha,hr,front⟩ := crossing hx hy (initial_width d) hm hb
    (fun j hj => hxy j (by omega))
  by_contra hn
  have only (r) (h : Effective d b r) : r = a :=
    h.unique ha (by_contra fun hne => hn ⟨r,a,h,ha,hne⟩)
  have wall : Wall d b := by
    intro r h
    rw [only r h,hr]
    decide
  have xy := (front x (Together.refl x m)).mp hx
  have yy := mt (front y (fun j hj => hxy j (by omega))).mpr hy
  obtain ⟨r,loc,hl⟩ := xy.continueAt yy (hxy _ le_rfl)
  rw [hb'] at loc
  obtain rfl : r = a := only r (effective loc ha.width hl)
  have lim := ((Win.advance loc hr hb').mp xy).limit
  simp only [List.length_append] at lim
  have he : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have zz := (front z (fun j hj => hxz j (by omega))).mp hz
  have hzw := zz.shift ha.width (by omega : 0 < m+1) le_rfl
    ((hxz _ le_rfl).symm.trans hb') wall hs
  apply hw
  apply (front w (fun j hj => hxw j (by omega))).mpr
  apply (Win.advance loc hr ((hxw _ le_rfl).symm.trans hb')).mpr
  simpa only [he,List.append_nil] using hzw

/-- On inputs up to five the large clock follows from the first gap
alone, so an arbitrary finite successful trace can be used. -/
theorem projected {w : List Bool} (hi : i+1 < 2^397)
    (h : Matches sat m i) (hm : 4 ≤ m) (hw : w.length ≤ m) (h5 : w.length ≤ 5) :
    Wins (descAt i) (w.map eBit) ↔ w ∈ sat.language := by
  have h4 := restrict sat m h hm
  have hu : 9 ≤ i := by
    have := first_gap (restrict sat 4 h4 (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  refine (wins_iff (Fourth.divide hi h4) ?_).trans (matched h hw)
  rw [List.length_map]
  apply (Nat.mul_le_mul (Fourth.few_states hi) (Nat.add_le_add_right h5 2)).trans
  exact le_trans (by decide : 60*(5+2) ≤ 2^9)
    ((Nat.pow_le_pow_left (by omega : 2 ≤ 2*w.length+2) 9).trans
      (Nat.pow_le_pow_right (by omega) hu))

theorem double_unit : [true,false,false,true,false] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil]
  rfl

theorem inner_empty : [true,false,false,false,false] ∉ sat.language := by
  rw [sat_language]
  rintro ⟨τ,h⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil] at h
  simp [Logic.PL.CNF.eval,Logic.PL.Clause.eval] at h

theorem zero_of_tests (hx : Wins d [1,0,0,1,0]) (hy : ¬ Wins d [1,0,0,0,0])
    (hz : Wins d [1,0,0]) (hw : ¬ Wins d [1,0,0,0]) :
    ∃ a r, Effective d 0 a ∧ Effective d 0 r ∧ a.1 ≠ r.1 := by
  apply two_effective hx hy hz hw (by decide : 1 ≤ 2) rfl rfl
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [inputSymbol,show 2+1+k ≠ 0 by omega,show 2+1+k+1 ≠ 0 by omega,
    ite_false,show 2+1+k-1 = k+2 by omega,show 2+1+k+1-1 = k+3 by omega,
    List.drop_succ_cons]

theorem zero (hi : i+1 < 2^397) (h : Matches sat 5 i) :
    ∃ a b : Entry, Effective (descAt i) 0 a ∧ Effective (descAt i) 0 b ∧ a.1 ≠ b.1 := by
  apply zero_of_tests
  · exact (projected (w:=[true,false,false,true,false]) hi h (by decide) le_rfl le_rfl).mpr
      double_unit
  · exact mt (projected (w:=[true,false,false,false,false]) hi h (by decide) le_rfl le_rfl).mp
      inner_empty
  · exact (projected (w:=[true,false,false]) hi h (by decide) (by decide) (by decide)).mpr
      (Fourth.three false false)
  · exact mt (projected (w:=[true,false,false,false]) hi h (by decide) (by decide)
      (by decide)).mp (four_no false)

/-- On a symbol with no left motion, a difference farther on forces a
finite segment of stationary steps followed by one move to the right.
Both the segment's output and its target are independent of position. -/
theorem leave (hx : Win d x v p o) (hy : ¬Win d y v p o)
    (hw : v.2.length = d.tapes) (hs : inputSymbol x p = some b)
    (ht : inputSymbol y p = some b) (ha : Wall d b) :
    ∃ r u, Effective d b r ∧ r.2.inputTape = .pos ∧
      ∀ z j out, inputSymbol z j = some b → (Win d z v j out ↔
        Win d z (target r) (j+1) (out ++ u)) := by
  induction hx with
  | stop loc => exact (hy (.stop (by rw [ht,←hs,loc]))).elim
  | @step v p o r loc tail ih =>
    have hn : ¬Win d y (target r) (moveInput p (inputSymbol x p) r.2.inputTape)
        (o ++ r.2.output.toList) := by
      intro h
      apply hy
      apply Win.step (r:=r) (by rw [ht,←hs,loc])
      rwa [ht,←hs]
    have live : r.2.state ≠ none := by
      intro hh
      have hd : (target r).1 = none := hh
      exact hn ((Win.dead hd).mpr ((Win.dead hd).mp tail))
    rw [hs] at loc
    have he := effective loc hw live
    cases hm : r.2.inputTape with
    | neg_one => exact (ha r he hm).elim
    | one => exact ⟨r,_,he,hm,fun _ _ _ hz => Win.advance loc hm hz⟩
    | zero =>
      obtain ⟨a,u,hu,hp,go⟩ := ih hn (width loc hw)
        (by rw [hm];exact hs) (by rw [hm];exact ht)
      refine ⟨a,r.2.output.toList ++ u,hu,hp,fun z j out hz => ?_⟩
      rw [Win.next (r:=r) (by rw [hz,loc]),hm,←List.append_assoc]
      exact go z j _ hz

/-- The second traversal of the symbol b may traverse stationary rows.
A third copy forces that entire segment to emit nothing. -/
theorem two_moving {w : List ℕ} (hx : Wins d x) (hy : ¬Wins d y)
    (hz : Wins d z) (hw : ¬Wins d w) (hb : inputSymbol x 1 = some b)
    (hb' : inputSymbol x 2 = some b) (hb'' : inputSymbol x 3 = some b)
    (hxy : Together x y 2) (hxz : Together x z 1) (hxw : Together x w 2)
    (hs : ∀ j ≥ 1, inputSymbol z j = inputSymbol w (j+1)) :
    ∃ a r, Moving d b a ∧ Moving d b r ∧ a.1 ≠ r.1 := by
  obtain ⟨a,u,ha,hr,front⟩ := crossing hx hy (initial_width d) le_rfl hb
    (fun j hj => hxy j (by omega))
  by_contra hn
  have hma : Moving d b a := ⟨ha,by rw [hr];decide⟩
  have only (r) (h : Moving d b r) : r = a :=
    h.1.unique ha (by_contra fun hne => hn ⟨r,a,h,hma,hne⟩)
  have wall : Wall d b := by
    intro r h hm
    have he := only r ⟨h,by rw [hm];decide⟩
    rw [he,hr] at hm
    contradiction
  have xx := (front x (Together.refl x 1)).mp hx
  have yy := mt (front y (fun j hj => hxy j (by omega))).mpr hy
  obtain ⟨r,q,he,hp,go⟩ := leave xx yy ha.width hb' ((hxy _ le_rfl).symm.trans hb') wall
  obtain rfl : r = a := only r ⟨he,by rw [hp];decide⟩
  have lim := ((go x 3 _ hb'').mp ((go x 2 _ hb').mp xx)).limit
  simp only [List.length_append] at lim
  have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
  have zz := (front z hxz).mp hz
  have hzw := zz.shift ha.width (by decide : 0 < 1) (by decide : 1 ≤ 1+1)
    ((hxz _ le_rfl).symm.trans hb) wall hs
  apply hw
  apply (front w (fun j hj => hxw j (by omega))).mpr
  apply (go w 2 _ ((hxw _ le_rfl).symm.trans hb')).mpr
  simpa only [hq,List.append_nil] using hzw

theorem one_of_tests (hx : Wins d [1,1,1,0])
    (hz : Wins d [1,0,0]) (hw : ¬ Wins d [1,1,0,0]) :
    ∃ a r, Moving d 1 a ∧ Moving d 1 r ∧ a.1 ≠ r.1 := by
  apply two_moving hx hw hz hw rfl rfl rfl
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  · intro j hj; interval_cases j <;> rfl
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [inputSymbol,show 1+k ≠ 0 by omega,show 1+k+1 ≠ 0 by omega,
    ite_false,show 1+k-1 = k by omega,show 1+k+1-1 = k+1 by omega,
    List.drop_succ_cons]

theorem one (hi : i+1 < 2^397) (h : Matches sat 4 i) :
    ∃ a b : Entry, Moving (descAt i) 1 a ∧ Moving (descAt i) 1 b ∧ a.1 ≠ b.1 := by
  have hn : ¬Wins (descAt i) [1,1,0,0] :=
    mt (projected (w:=[true,true,false,false]) hi h le_rfl le_rfl (by decide)).mp (four_no true)
  apply one_of_tests _ _ hn
  · exact (projected (w:=[true,true,true,false]) hi h le_rfl le_rfl (by decide)).mpr
      (four_yes true)
  · exact (projected (w:=[true,false,false]) hi h le_rfl (by decide) (by decide)).mpr
      (Fourth.three false false)

/-- At a specified symbol every continuing row moves, and its direction
determines the entire row. -/
structure Directed (d : Desc) (b : ℕ) : Prop where
  moves : ∀ r, Effective d b r → r.2.inputTape ≠ 0
  unique : ∀ r a, Effective d b r → Effective d b a → r.2.inputTape = a.2.inputTape → r = a

/-- Relate head positions when contracting the leading block b,b,b to b,b.
At its middle cell remember the source and output from the incoming step. -/
inductive Fold (d : Desc) (b : ℕ) : View → ℕ → List ℕ → ℕ → Prop
  | before {v : View} {p : ℕ} {o : List ℕ} (hp : p ≤ 1) : Fold d b v p o p
  | after {v : View} {p : ℕ} {o : List ℕ} (hp : 3 ≤ p) : Fold d b v p o (p-1)
  | forward {a : Entry} {u : List ℕ} (ha : Effective d b a) (hm : a.2.inputTape = .pos) :
      Fold d b (target a) 2 (u ++ a.2.output.toList) 2
  | backward {a : Entry} {u : List ℕ} (ha : Effective d b a) (hm : a.2.inputTape = .neg) :
      Fold d b (target a) 2 (u ++ a.2.output.toList) 1

variable {j : ℕ}

theorem Fold.same (h : Fold d b v p o j) (z : List ℕ) :
    inputSymbol (b::b::b::z) p = inputSymbol (b::b::z) j := by
  cases h with
  | before hp => interval_cases p <;> rfl
  | forward | backward => rfl
  | after hp =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
    simp only [inputSymbol,show 3+k ≠ 0 by omega,show k+2 ≠ 0 by omega,
      ite_false,show 3+k-1 = k+2 by omega,show k+2-1 = k+1 by omega,List.drop_succ_cons]

theorem Fold.advance (h : Fold d b v p o j) (hu : Directed d b)
    (hl : lookup d v (inputSymbol (b::b::b::z) p) = some r)
    (hw : v.2.length = d.tapes) (hn : r.2.state ≠ none)
    (hs : (o ++ r.2.output.toList).length ≤ 1) :
    let s := inputSymbol (b::b::b::z) p
    let q := moveInput p s r.2.inputTape
    let u := o ++ r.2.output.toList
    Fold d b (target r) q u (moveInput j s r.2.inputTape) ∨
      (target r = v ∧ u = o ∧ Fold d b (target r) q u j) := by
  dsimp only
  cases h with
  | before hp =>
    left
    by_cases hx : p = 1 ∧ r.2.inputTape = .pos
    · obtain ⟨rfl,hr⟩ := hx
      rw [hr]
      exact .forward (effective hl hw hn) hr
    apply Fold.before
    cases hm : r.2.inputTape with
    | zero => exact hp
    | neg_one => simp only [moveInput];omega
    | one =>
      have he : p ≠ 1 := fun e => hx ⟨e,hm⟩
      simp only [moveInput];split <;> omega
  | after hp =>
    left
    by_cases hx : p = 3 ∧ r.2.inputTape = .neg
    · obtain ⟨rfl,hr⟩ := hx
      rw [hr]
      exact .backward (effective hl hw hn) hr
    have he {s : Option ℕ} (m : SignType) :
        moveInput (p-1) s m = moveInput p s m - 1 := by
      cases m <;> simp [moveInput,show p ≠ 0 by omega,show p-1 ≠ 0 by omega]
      split <;> omega
    rw [he]
    apply Fold.after
    cases hm : r.2.inputTape with
    | zero => exact hp
    | one => simp only [moveInput];split <;> omega
    | neg_one =>
      have hy : p ≠ 3 := fun e => hx ⟨e,hm⟩
      simp only [moveInput];omega
  | @forward a u ha hm =>
    have hr : Effective d b r := effective hl hw hn
    cases he : r.2.inputTape with
    | zero => exact (hu.moves r hr he).elim
    | neg_one => exact .inl (.before (by decide : 1 ≤ 1))
    | one =>
      obtain rfl : r = a := hu.unique r a hr ha (he.trans hm.symm)
      right
      simp only [List.length_append] at hs
      have hh : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
      refine ⟨rfl,by rw [hh,List.append_nil],?_⟩
      exact .after (by decide : 3 ≤ 3)
  | @backward a u ha hm =>
    have hr : Effective d b r := effective hl hw hn
    cases he : r.2.inputTape with
    | zero => exact (hu.moves r hr he).elim
    | one => exact .inl (.after (by decide : 3 ≤ 3))
    | neg_one =>
      obtain rfl : r = a := hu.unique r a hr ha (he.trans hm.symm)
      right
      simp only [List.length_append] at hs
      have hh : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
      refine ⟨rfl,by rw [hh,List.append_nil],?_⟩
      exact .before (by decide : 1 ≤ 1)

theorem Fold.transport (h : Win d (b::b::b::z) v p o) (hu : Directed d b)
    (hw : v.2.length = d.tapes) (hf : Fold d b v p o j) :
    Win d (b::b::z) v j o := by
  induction h generalizing j with
  | stop loc => exact .stop (by rw [←hf.same z,loc])
  | @step v p o r loc tail ih =>
    have he := hf.same z
    have hy : lookup d v (inputSymbol (b::b::z) j) = some r := by rw [←he,loc]
    by_cases hn : r.2.state = none
    · have hd : (target r).1 = none := hn
      exact .step hy ((Win.dead hd).mpr ((Win.dead hd).mp tail))
    rcases hf.advance hu loc hw hn tail.limit with hgo | ⟨hv,ho,hstay⟩
    · apply Win.step hy
      rw [←he]
      exact ih (width loc hw) hgo
    have ht := ih (width loc hw) hstay
    rwa [hv,ho] at ht

theorem Directed.contract (hu : Directed d b) (hx : Wins d (b::b::b::z)) :
    Wins d (b::b::z) :=
  Fold.transport hx hu (initial_width d) (.before le_rfl)

/-- Remove k cells before a wall while transferring a successful suffix. -/
theorem Win.strip {k : ℕ} (h : Win d x v p o) (hw : v.2.length = d.tapes)
    (hm : k < m) (hp : m ≤ p) (hb : inputSymbol x m = some b) (ha : Wall d b)
    (agree : ∀ j ≥ m, inputSymbol x j = inputSymbol y (j-k)) :
    Win d y v (p-k) o := by
  induction h with
  | @stop v p loc => exact .stop (by rw [← agree p hp, loc])
  | @step v p o r loc tail ih =>
    apply Win.step (r:=r) (by rw [←agree p hp, loc])
    have he {s : Option ℕ} (u : SignType) :
        moveInput (p-k) s u = moveInput p s u - k := by
      have hh := move_shift (s:=s) (k:=k) u (by omega : 0 < p-k)
      rw [Nat.sub_add_cancel (by omega : k ≤ p)] at hh
      omega
    rw [←agree p hp,he]
    by_cases hr : r.2.state = none
    · have hd : (target r).1 = none := hr
      exact (Win.dead hd).mpr ((Win.dead hd).mp tail)
    apply ih (width loc hw)
    cases hs : r.2.inputTape with
    | zero => exact hp
    | one => simp only [moveInput]; split <;> omega
    | neg_one =>
      have hn : m ≠ p := by
        rintro rfl
        exact ha r (effective (by rw [hb] at loc; exact loc) hw hr) hs
      simp only [moveInput]
      omega

/-- A productive answer can also halt while emitting a symbol. -/
def Productive (d : Desc) (b : ℕ) (r : Entry) : Prop :=
  locate d r.1 = some r ∧ Fourth.takes d (some b) r

theorem Effective.productive (hr : Effective d b r) : Productive d b r :=
  ⟨hr.1,hr.takes⟩

theorem Productive.unique (ha : Productive d b a) (hr : Productive d b r) (he : a.1 = r.1) :
    a = r := Option.some.inj (ha.1.symm.trans (by rw [he,hr.1]))

theorem productive (h : lookup d v (some b) = some r)
    (hw : v.2.length = d.tapes) (hl : Live r.2) : Productive d b r := by
  obtain ⟨hm,he,hs⟩ := lookup_spec h
  exact ⟨hm,⟨(locate_spec hm).1,hs,hl⟩,by rw [he,hw]⟩

theorem origin_eq (h : lookup d v s = some r) : v = (some r.1.state,r.1.work) := by
  obtain ⟨q,hq,hr⟩ := Option.bind_eq_some_iff.mp h
  rw [(locate_spec hr).2]
  exact Prod.ext hq rfl

theorem Win.last_output (h : Win d x v p o) (hs : inputSymbol x p = some b)
    (hw : v.2.length = d.tapes)
    (hn : ∀ r, lookup d v (some b) = some r → Productive d b r → False) :
    o = [1] := by
  cases h with
  | stop => rfl
  | @step _ _ _ r loc tail =>
    rw [hs] at loc
    have he : ¬ Live r.2 := fun hl => hn r loc (productive loc hw hl)
    rw [Live,not_or,not_not,not_not] at he
    have ho := (Win.dead (show (target r).1 = none from he.1)).mp tail
    simpa only [he.2,Option.toList_none,List.append_nil] using ho

structure Tests (d : Desc) : Prop where
  no1 : ¬ Wins d [1]
  yes11 : Wins d [1,1]
  yes100 : Wins d [1,0,0]
  yes111 : Wins d [1,1,1]
  yes1110 : Wins d [1,1,1,0]
  yes1111 : Wins d [1,1,1,1]
  no1100 : ¬ Wins d [1,1,0,0]
  no1101 : ¬ Wins d [1,1,0,1]
  yes11011 : Wins d [1,1,0,1,1]
  yes11100 : Wins d [1,1,1,0,0]

structure Leads (d : Desc) (a r : Entry) : Prop where
  fst : lookup d (view₀ d) (some 1) = some a
  snd : lookup d (target a) (some 1) = some r
  ca : Effective d 1 a
  cr : Effective d 1 r
  ma : a.2.inputTape = .pos
  mr : r.2.inputTape = .pos

theorem leads (h : Tests d) (hp : ∀ r, Effective d 1 r → r.2.inputTape = .pos) :
    ∃ a r, Leads d a r := by
  have hx : Win d [1,1,1,0] (view₀ d) 1 [] := h.yes1110
  obtain ⟨a,ha,hl⟩ := hx.continueAt h.no1100 rfl
  have ca := effective (b:=1) ha (initial_width d) hl
  have ma := hp a ca
  have hy := (Win.advance (b:=1) ha ma (by rfl : inputSymbol [1,1,1,0] 1 = some 1)).mp hx
  have hn := mt (Win.advance (b:=1) ha ma (by rfl : inputSymbol [1,1,0,0] 1 = some 1)).mpr
    h.no1100
  obtain ⟨r,hr,ht⟩ := hy.continueAt hn rfl
  have cr := effective (b:=1) hr ca.width ht
  exact ⟨a,r,ha,hr,ca,cr,ma,hp r cr⟩

theorem Leads.head (h : Leads d a r) (w : List ℕ) : Wins d (1::w) ↔
    Win d (1::w) (target a) 2 a.2.output.toList :=
  Win.advance (p:=1) (o:=[]) h.fst h.ma rfl

theorem Leads.pair (h : Leads d a r) (w : List ℕ) : Wins d (1::1::w) ↔
    Win d (1::1::w) (target r) 3 (a.2.output.toList ++ r.2.output.toList) :=
  (h.head _).trans (Win.advance (p:=2) h.snd h.mr rfl)

/-- The second row cannot apply again on a third 1. Such a repeat
would be silent, and could be inserted in 100 to accept 1100. -/
theorem Leads.not_snd (h : Leads d a r) (ht : Tests d) (hw : Wall d 1) :
    lookup d (target r) (some 1) ≠ some r := by
  intro loc
  have he := (origin_eq h.snd).trans (origin_eq loc).symm
  have lim := ((Win.advance (p:=3) loc h.mr
    (by rfl : inputSymbol [1,1,1] 3 = some 1)).mp ((h.pair _).mp ht.yes111)).limit
  simp only [List.length_append] at lim
  have hz : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have hh : ∀ j ≥ 1, inputSymbol [1,0,0] j = inputSymbol [1,1,0,0] (j+1) := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [inputSymbol,show 1+k ≠ 0 by omega,show 1+k+1 ≠ 0 by omega,ite_false,
      show 1+k-1 = k by omega,show 1+k+1-1 = k+1 by omega,List.drop_succ_cons]
  have hy := ((h.head _).mp ht.yes100).shift h.ca.width (by decide : 0 < 1)
    (by decide : 1 ≤ 2) rfl hw hh
  apply ht.no1100
  apply (h.pair _).mpr
  rw [hz,List.append_nil,←he]
  exact hy

/-- A return to the first 1 key gives a silent two-cycle.
It would transport acceptance of 111 to acceptance of 1. -/
theorem Leads.not_fst (h : Leads d a r) (ht : Tests d) (hw : Wall d 1) :
    lookup d (target r) (some 1) ≠ some a := by
  intro loc
  have h3 := (Win.advance (p:=3) loc h.ma
    (by rfl : inputSymbol [1,1,1,1] 3 = some 1)).mp ((h.pair _).mp ht.yes1111)
  have lim := ((Win.advance (p:=4) h.snd h.mr
    (by rfl : inputSymbol [1,1,1,1] 4 = some 1)).mp h3).limit
  simp only [List.length_append] at lim
  have ha : a.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have hr : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have hh : ∀ j ≥ 3, inputSymbol [1,1,1] j = inputSymbol [1] (j-2) := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [inputSymbol,show 3+k ≠ 0 by omega,show 3+k-2 = k+1 by omega,
      show k+1 ≠ 0 by omega,ite_false,show 3+k-1 = k+2 by omega,show k+1-1 = k by omega,
      List.drop_succ_cons]
  have hy := (Win.advance (p:=3) loc h.ma
    (by rfl : inputSymbol [1,1,1] 3 = some 1)).mp ((h.pair _).mp ht.yes111)
  have hs := hy.strip h.ca.width (by decide : 2 < 3) (by decide : 3 ≤ 3+1) rfl hw hh
  apply ht.no1
  apply (h.head _).mpr
  simpa only [ha,hr,List.append_nil] using hs

theorem Leads.emitted (h : Leads d a r) (ht : Tests d) (hw : Wall d 1)
    (hd : ∀ e, Productive d 1 e → e = a ∨ e = r) :
    a.2.output.toList ++ r.2.output.toList = [1] := by
  apply ((h.pair _).mp ht.yes111).last_output (b:=1) rfl h.cr.width
  intro e loc he
  rcases hd e he with rfl | rfl
  · exact h.not_fst ht hw loc
  exact h.not_snd ht hw loc

theorem Leads.impossible (h : Leads d a r) (ht : Tests d) (hw : Wall d 1)
    (hd : ∀ e, Productive d 1 e → e = a ∨ e = r) : False := by
  have hout := h.emitted ht hw hd
  have hx := (h.pair _).mp ht.yes11011
  have hy := mt (h.pair _).mpr ht.no1101
  rw [hout] at hx hy
  have hxy : Together [1,1,0,1,1] [1,1,0,1] 3 := by
    intro j hj; interval_cases j <;> rfl
  obtain ⟨e,u,he,_,front⟩ := crossing hx hy h.cr.width le_rfl (b:=0) rfl hxy
  have xx := (front _ (Together.refl _ _)).mp hx
  have yy := mt (front _ hxy).mpr hy
  have lim := xx.limit
  simp only [List.length_append,List.length_cons,List.length_nil] at lim
  have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : e.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hu,hs,List.append_nil,List.append_nil] at xx yy
  obtain ⟨k,hk,hl⟩ := xx.continueAt yy rfl
  change lookup d (target e) (some 1) = some k at hk
  rcases hd k (effective hk he.width hl).productive with h'|h' <;> subst k
  · have h4 := (Win.advance (p:=4) hk h.ma
      (by rfl : inputSymbol [1,1,0,1,1] 4 = some 1)).mp xx
    have hh := ((Win.advance (p:=5) h.snd h.mr
      (by rfl : inputSymbol [1,1,0,1,1] 5 = some 1)).mp h4).limit
    rw [List.append_assoc,hout] at hh
    contradiction
  have h4 := (Win.advance (p:=4) hk h.mr
    (by rfl : inputSymbol [1,1,0,1,1] 4 = some 1)).mp xx
  have hh := h4.limit
  simp only [List.length_append,List.length_cons,List.length_nil] at hh
  have hr : r.2.output.toList = [] := List.length_eq_zero_iff.mp (by omega)
  have hsuf : ∀ j ≥ 2, inputSymbol [1,1] j = inputSymbol [1,1,0,1] (j+2) := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [inputSymbol,show 2+k ≠ 0 by omega,show 2+k+2 ≠ 0 by omega,ite_false,
      show 2+k-1 = k+1 by omega,show 2+k+2-1 = k+3 by omega,List.drop_succ_cons]
  have h2 := (h.pair _).mp ht.yes11
  rw [hout] at h2
  apply yy
  apply (Win.advance (p:=4) hk h.mr (by rfl : inputSymbol [1,1,0,1] 4 = some 1)).mpr
  rw [hr,List.append_nil]
  exact h2.shift h.cr.width (by decide : 0 < 2) (by decide : 2 ≤ 3) rfl hw hsuf

/-- Two moving continuing answers and a third productive answer on 1.
The third answer is allowed to halt while emitting a symbol. -/
theorem three_of_tests (ht : Tests d) :
    ∃ a r e, Moving d 1 a ∧ Moving d 1 r ∧ Productive d 1 e ∧
      a.1 ≠ r.1 ∧ a.1 ≠ e.1 ∧ r.1 ≠ e.1 := by
  obtain ⟨a,r,ha,hr,hne⟩ := one_of_tests ht.yes1110 ht.yes100 ht.no1100
  by_contra hn
  have table (e) (he : Productive d 1 e) : e = a ∨ e = r := by
    by_contra! h
    exact hn ⟨a,r,e,ha,hr,he,hne,fun hh => h.1 (he.unique ha.1.productive hh.symm),
      fun hh => h.2 (he.unique hr.1.productive hh.symm)⟩
  have same : a.2.inputTape = r.2.inputTape := by
    by_contra hd
    have hu : Directed d 1 := by
      constructor
      · intro u h
        rcases table u h.productive with h'|h' <;> subst u
        · exact ha.2
        exact hr.2
      intro u v h₁ h₂ he
      rcases table u h₁.productive with h|h <;> subst u <;>
        rcases table v h₂.productive with h|h <;> subst v
      · rfl
      · exact (hd he).elim
      · exact (hd he.symm).elim
      rfl
    exact ht.no1100 (hu.contract ht.yes11100)
  have all (u) (h : Effective d 1 u) : u.2.inputTape = r.2.inputTape := by
    rcases table u h.productive with he|he <;> rw [he]
    exact same
  obtain ⟨k,_,he,hp,_⟩ := crossing ht.yes1110 ht.no1100 (initial_width d)
    (le_refl 1) (b:=1) rfl (by intro j hj;interval_cases j <;> rfl)
  have pos (u) (h : Effective d 1 u) : u.2.inputTape = .pos :=
    (all u h).trans ((all k he).symm.trans hp)
  have wall : Wall d 1 := fun u h => by rw [pos u h]; decide
  obtain ⟨f,s,hfs⟩ := leads ht pos
  have ne : f ≠ s := by
    intro eq
    apply hfs.not_snd ht wall
    rw [←eq]
    exact hfs.snd.trans (congrArg some eq.symm)
  apply hfs.impossible ht wall
  intro e he
  have hf := table f hfs.ca.productive
  have hs := table s hfs.cr.productive
  have hh := table e he
  grind

theorem raw11011 : [true,true,false,true,true] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil]
  rfl

theorem raw11100 : [true,true,true,false,false] ∈ sat.language := by
  rw [sat_language]
  refine ⟨fun _ => false,?_⟩
  simp only [cnfDecoder,Decoder.list,frames_cons,undelimit,dropDelimited,
    List.map_cons,frames_nil,List.map_nil]
  rfl

theorem tests (hi : i+1 < 2^397) (h : Matches sat 5 i) : Tests (descAt i) := by
  have pos {w : List Bool} (hw : w.length ≤ 5) (hy : w ∈ sat.language) :
      Wins (descAt i) (w.map eBit) := (projected hi h (by decide) hw hw).mpr hy
  have neg {w : List Bool} (hw : w.length ≤ 5) (hy : w ∉ sat.language) :
      ¬Wins (descAt i) (w.map eBit) := mt (projected hi h (by decide) hw hw).mp hy
  constructor
  · exact neg (by decide : [true].length ≤ 5) (one_no true)
  · exact pos (by decide : [true,true].length ≤ 5) (pair_yes true)
  · exact pos (by decide : [true,false,false].length ≤ 5) (Fourth.three false false)
  · exact pos (by decide : [true,true,true].length ≤ 5) (Fourth.three true true)
  · exact pos (by decide : [true,true,true,false].length ≤ 5) (four_yes true)
  · exact pos (by decide : [true,true,true,true].length ≤ 5) (Fourth.four true true)
  · exact neg (by decide : [true,true,false,false].length ≤ 5) (four_no true)
  · exact neg (by decide : [true,true,false,true].length ≤ 5) (Fourth.ends_empty true true)
  · exact pos (w:=[true,true,false,true,true]) le_rfl raw11011
  exact pos (w:=[true,true,true,false,false]) le_rfl raw11100

theorem three (hi : i+1 < 2^397) (h : Matches sat 5 i) :
    ∃ a r e, Moving (descAt i) 1 a ∧ Moving (descAt i) 1 r ∧ Productive (descAt i) 1 e ∧
      a.1 ≠ r.1 ∧ a.1 ≠ e.1 ∧ r.1 ≠ e.1 := three_of_tests (tests hi h)

theorem zero_pair (hi : i+1 < 2^397) (h : Matches sat 5 i) :
    ∃ a r, Moving (descAt i) 0 a ∧ Effective (descAt i) 0 r ∧ a.1 ≠ r.1 := by
  have hn : ¬ Wins (descAt i) [1,0,0,0] :=
    mt (projected (w:=[true,false,false,false]) hi h (by decide) (by decide)
      (by decide)).mp (four_no false)
  obtain ⟨a,_,ha,hm,_⟩ := crossing (tests hi h).yes100 hn (initial_width _)
    (by decide : 1 ≤ 2) (b:=0) rfl (by intro j hj;interval_cases j <;> rfl)
  have ma : Moving (descAt i) 0 a := ⟨ha,by rw [hm];decide⟩
  obtain ⟨u,v,hu,hv,ne⟩ := zero hi h
  by_cases he : a.1 = u.1
  · exact ⟨a,v,ma,hv,fun hf => ne (he.symm.trans hf)⟩
  exact ⟨a,u,ma,hu,he⟩

/-! ## Charging the six distinct keys -/

namespace Charge

/-- For a bit key, charge the unary state if the work list is empty.
Otherwise the mandatory delimiter and the work list pay at least four. -/
def source (k : Key) := if k.work = [] then k.state else 1

def key (k : Key) : ℕ :=
  match k.input with
  | none => 0
  | some b => 6 + 4*b + 4*source k

def motion (a : Act) := if a.inputTape = 0 then 0 else 2

def weight (r : Entry) := if Live r.2 then 5 + key r.1 + motion r.2 else 0

theorem key_size (w : Bits) : key (keyDecoder.decode w) ≤ 2*w.length := by
  cases hs : (keyDecoder.decode w).input with
  | none => simp [key,hs]
  | some b =>
    by_cases hw : (keyDecoder.decode w).work = []
    · simp only [key,hs,source,hw,ite_true]
      have he : (keyDecoder.decode w).state = (undelimit w).length := rfl
      change symDecoder.decode (undelimit (dropDelimited w)) = some b at hs
      have hl := sym_size hs
      have h₁ := length_undelimit_add_dropDelimited_le (dropDelimited w)
      have h₂ := rest_cost w (by omega)
      omega
    have h := Fourth.key w
    simp only [key,hs,source,ite_eq_right hw,Fourth.price] at h ⊢
    omega

theorem action_size (w : Bits) (h : Live (actDecoder.decode w)) :
    4 + motion (actDecoder.decode w) + Fourth.extra (actDecoder.decode w) ≤ w.length := by
  have h₁ := Fourth.suffix w h
  have h₂ := rest_cost (dropDelimited w) (by omega)
  have h₃ := rest_cost w (by omega)
  unfold motion
  split
  · omega
  next hm =>
    have hn : undelimit w ≠ [] := by
      change signDecoder.decode (undelimit w) ≠ 0 at hm
      intro he
      rw [he] at hm
      exact hm rfl
    have := List.length_pos_iff.mpr hn
    omega

theorem row_size (w : Bits) :
    weight (row w) + Fourth.extra (row w).2 ≤ w.length := by
  change weight (keyDecoder.decode (undelimit w),actDecoder.decode (dropDelimited w)) +
    Fourth.extra (actDecoder.decode (dropDelimited w)) ≤ w.length
  simp only [weight]
  split
  next h =>
    have hk := key_size (undelimit w)
    have hu := action_size (dropDelimited w) h
    have hv := rest_cost w (by omega)
    omega
  next h =>
    have hn : (actDecoder.decode (dropDelimited w)).output ≠ some 1 :=
      fun he => h (.inr (by rw [he];simp))
    simp [Fourth.extra,hn]

theorem headers (w : Bits) (hr : 6 ≤ (decodeDesc (undelimit w)).table.length) :
    let y := dropDelimited (dropDelimited (undelimit w))
    4*((frames y).map List.length).sum + 14 ≤ w.length := by
  let v := undelimit w
  let y := dropDelimited (dropDelimited v)
  change 6 ≤ ((frames y).map row).length at hr
  rw [List.length_map] at hr
  have hp := parts y
  have h₁ := Fourth.lengths y
  have hy : 0 < (dropDelimited (dropDelimited v)).length := lt_of_lt_of_le (by omega) hp
  have h₂ := rest_cost _ hy
  have h₃ := rest_cost v (by omega)
  have h₄ : 2*v.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  change 4*((frames y).map List.length).sum + 14 ≤ w.length
  unfold y at *
  omega

def cost (d : Desc) := ∑ r ∈ d.table.toFinset, weight r

theorem aggregate (w : Bits) (hr : 6 ≤ (decodeDesc (undelimit w)).table.length)
    (ha : Accepts (decodeDesc (undelimit w)) [] t) :
    4*(cost (decodeDesc (undelimit w))+2) + 14 ≤ w.length := by
  let d := decodeDesc (undelimit w)
  let y := dropDelimited (dropDelimited (undelimit w))
  let charge (r : Entry) := weight r + Fourth.extra r.2
  have hh : d.table = (frames y).map row := rfl
  have hs : ∑ r ∈ d.table.toFinset, charge r ≤ ((frames y).map List.length).sum := by
    apply (Fourth.list_sum charge d.table).trans
    rw [hh,List.map_map]
    exact List.sum_le_sum fun z _ => row_size z
  have hu : 2 ≤ ∑ r ∈ d.table.toFinset, Fourth.extra r.2 := by
    obtain ⟨r,hrr,he⟩ := Fourth.occurs ha
    have h := Finset.single_le_sum (f:=fun r : Entry => Fourth.extra r.2)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hrr)
    rwa [Fourth.extra,ite_eq_left he] at h
  change 4*(cost d+2)+14 ≤ w.length
  simp only [charge,Finset.sum_add_distrib] at hs
  unfold cost
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4
    ((Nat.add_le_add_left hu _).trans hs)) _).trans (headers w hr)

variable {u v n e : Entry}

theorem source_ne (ha : Fourth.takes d (some b) a) (hr : Fourth.takes d (some b) r)
    (hne : a.1 ≠ r.1) (hd : d.tapes = 0) : source a.1 ≠ source r.1 := by
  have h₁ := List.length_eq_zero_iff.mp (ha.2.trans hd)
  have h₂ := List.length_eq_zero_iff.mp (hr.2.trans hd)
  simp only [source,h₁,h₂,ite_true]
  intro he
  apply hne
  exact (show ∀ x y : Key,
      x.state = y.state → x.input = y.input → x.work = y.work → x = y
      by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _ he
    (ha.1.2.1.trans hr.1.2.1.symm) (h₁.trans h₂.symm)

theorem source_eq (ha : Fourth.takes d (some b) a) (hd : d.tapes ≠ 0) :
    source a.1 = 1 := by
  have h : a.1.work ≠ [] := fun e => hd (ha.2.symm.trans (by rw [e];rfl))
  rw [source,ite_eq_right h]

theorem sources2 (ha : Fourth.takes d (some b) a) (hr : Fourth.takes d (some b) r)
    (hne : a.1 ≠ r.1) : 1 ≤ source a.1 + source r.1 := by
  by_cases hd : d.tapes = 0
  · have := source_ne ha hr hne hd
    omega
  rw [source_eq ha hd,source_eq hr hd]
  decide

theorem sources3 (ha : Fourth.takes d (some b) a) (hr : Fourth.takes d (some b) r)
    (he : Fourth.takes d (some b) e) (har : a.1 ≠ r.1) (hae : a.1 ≠ e.1)
    (hre : r.1 ≠ e.1) : 3 ≤ source a.1 + source r.1 + source e.1 := by
  by_cases hd : d.tapes = 0
  · have := source_ne ha hr har hd
    have := source_ne ha he hae hd
    have := source_ne hr he hre hd
    omega
  rw [source_eq ha hd,source_eq hr hd,source_eq he hd]

theorem bit (hr : Fourth.takes d (some b) r) :
    weight r = 11 + 4*b + 4*source r.1 + motion r.2 := by
  simp only [weight,ite_eq_left hr.1.2.2,key,hr.1.2.1]
  omega

theorem blank (hr : Fourth.takes d none r) : 5 ≤ weight r := by
  simp only [weight,ite_eq_left hr.1.2.2]
  omega

theorem moved (hr : Moving d b r) : motion r.2 = 2 :=
  ite_eq_right hr.2

theorem six_weights (hn : Fourth.takes d none n)
    (hu : Moving d 0 u) (hv : Effective d 0 v) (huv : u.1 ≠ v.1)
    (ha : Moving d 1 a) (hr : Moving d 1 r) (he : Productive d 1 e)
    (har : a.1 ≠ r.1) (hae : a.1 ≠ e.1) (hre : r.1 ≠ e.1) :
    94 ≤ weight n + weight u + weight v + weight a + weight r + weight e := by
  have hz := sources2 hu.1.takes hv.takes huv
  have ho := sources3 ha.1.takes hr.1.takes he.2 har hae hre
  have hh := blank hn
  rw [bit hu.1.takes,bit hv.takes,bit ha.1.takes,bit hr.1.takes,bit he.2,
    moved hu,moved ha,moved hr]
  omega

open Finset in
theorem six_distinct (hn : Fourth.takes d none n)
    (hu : Fourth.takes d (some 0) u) (hv : Fourth.takes d (some 0) v) (huv : u ≠ v)
    (ha : Fourth.takes d (some 1) a) (hr : Fourth.takes d (some 1) r)
    (he : Fourth.takes d (some 1) e) (har : a ≠ r) (hae : a ≠ e) (hre : r ≠ e) :
    6 ≤ d.table.length ∧
      weight n + weight u + weight v + weight a + weight r + weight e ≤ cost d := by
  have hnu := hn.ne hu (by decide)
  have hnv := hn.ne hv (by decide)
  have hna := hn.ne ha (by decide)
  have hnr := hn.ne hr (by decide)
  have hne := hn.ne he (by decide)
  have hua := hu.ne ha (by decide)
  have hur := hu.ne hr (by decide)
  have hue := hu.ne he (by decide)
  have hva := hv.ne ha (by decide)
  have hvr := hv.ne hr (by decide)
  have hve := hv.ne he (by decide)
  have hs : ({n,u,v,a,r,e} : Finset Entry) ⊆ d.table.toFinset := by
    simp [Finset.subset_iff,hn.1.1,hu.1.1,hv.1.1,ha.1.1,hr.1.1,he.1.1]
  have hc := (card_le_card hs).trans (List.toFinset_card_le d.table)
  have hw := sum_le_sum_of_subset_of_nonneg (f:=weight) hs (by intros;omega)
  simpa [cost,hnu,hnv,hna,hnr,hne,huv,hua,hur,hue,hva,hvr,hve,har,hae,hre,
    add_assoc] using And.intro hc hw

theorem six (hn : Fourth.takes d none n)
    (hu : Moving d 0 u) (hv : Effective d 0 v) (huv : u.1 ≠ v.1)
    (ha : Moving d 1 a) (hr : Moving d 1 r) (he : Productive d 1 e)
    (har : a.1 ≠ r.1) (hae : a.1 ≠ e.1) (hre : r.1 ≠ e.1) :
    6 ≤ d.table.length ∧ 94 ≤ cost d := by
  obtain ⟨hl,hc⟩ := six_distinct hn hu.1.takes hv.takes
    (fun h => huv (congrArg Prod.fst h)) ha.1.takes hr.1.takes he.2
    (fun h => har (congrArg Prod.fst h)) (fun h => hae (congrArg Prod.fst h))
    (fun h => hre (congrArg Prod.fst h))
  exact ⟨hl,(six_weights hn hu hv huv ha hr he har hae hre).trans hc⟩

end Charge

theorem length_bound (hi : i+1 < 2^397) (h : Matches sat 5 i) :
    398 ≤ (Ladner.word i).length := by
  have hb : Accepts (descAt i) [] (Ladner.clock i 0) :=
    (matched h (w:=[]) (by decide)).mpr nil_yes
  obtain ⟨n,hn,hw,_⟩ := starts hb
  have ht : Fourth.takes (descAt i) none n := ⟨hn,hw⟩
  obtain ⟨u,v,hu,hv,huv⟩ := zero_pair hi h
  obtain ⟨a,r,e,ha,hr,he,har,hae,hre⟩ := three hi h
  obtain ⟨hl,hc⟩ := Charge.six ht hu hv huv ha hr he har hae hre
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hc 2)) 14).trans
    (Charge.aggregate (Ladner.word i) hl hb)

theorem fails (hi : i+1 < 2^397) : ¬ Matches sat 5 i := by
  intro h
  have hw := length_bound hi h
  exact hi.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 397 ≤ (Ladner.word i).length)).trans
    (Ladner.two_pow_length_word_le i))

theorem lower : 2^397 ≤ cutoff sat 5 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 5
  exact (le_of_not_gt (fun h => fails (i:=i.val) h hi)).trans i.isLt

theorem increase : cutoff sat 4 < cutoff sat 5 :=
  Fourth.through_four.trans_le lower

theorem error (hi : i+1 < 2^397) :
    ∃ x : List Bool, x.length ≤ 5 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  by_contra! h
  apply fails hi
  intro x hx
  rw [sat_language]
  exact h x hx

theorem rank_four (K : Type*) [Field K] {n m : ℕ}
    (hc : cutoff sat 5 ≤ n) (hm : 5 ≤ m) : 4 ≤ (grid sat n m K).rank :=
  Fourth.rank_four K increase hc hm

end QGCT.FixedWidth
