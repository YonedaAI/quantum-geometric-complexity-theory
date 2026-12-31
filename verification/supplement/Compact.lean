module

public import QGCT.Fourth.Horizon
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Compressing the finite two-way reader on the original SAT table
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset

namespace QGCT.Compact

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (State Signal Summary Reader pool limited)
open QGCT.Catalog.Split (Name sample span sample_length sample_sat)

variable {d : Desc} {x y z : List ℕ} {p t T b : ℕ} {s : State d}

/-- The three terminals are permanent rejection, success, and a
single remaining silent step to success. A live source needs just
one bit to say whether the sole output symbol has already appeared. -/
abbrev Q (d : Desc) := Option (Option (Option (↥(pool d) × Bool)))

def project : State d → Q d
  | (_,(false,false)) => none
  | (none,(_,b)) => if b then some none else none
  | (some none,(_,b)) => if b then some (some none) else none
  | (some (some k),(_,b)) => some (some (some (k,b)))

def embed : Q d → State d
  | none => (none,(false,false))
  | some none => (none,(false,true))
  | some (some none) => (some none,(false,true))
  | some (some (some (k,b))) => (some (some k),(!b,b))

theorem states (d : Desc) : Fintype.card (Q d) = 2*(pool d).card+3 := by
  simp [Q]
  omega

lemma project_embed (q : Q d) : project (embed q) = q := by
  rcases q with _|(_|(_|⟨k,b⟩))
  · rfl
  · rfl
  · rfl
  cases b <;> rfl

lemma live_embed (h : s.2 ≠ (true,true)) (hl : project s ≠ none) : embed (project s) = s := by
  rcases s with ⟨_|(_|k),a,b⟩ <;> cases a <;> cases b <;> simp_all [project,embed]

lemma valid_next (h : s.2 ≠ (true,true)) (p : ℕ) (a : Option ℕ) :
    (Transit.update d s p a).1.2 ≠ (true,true) := by
  unfold Transit.update
  split <;> try exact h
  unfold Transit.react
  split
  · exact h
  rename_i r _
  cases he : r.2.output
  · simpa [Transit.record,he] using h
  · simp [Transit.record]

lemma dead_test (hs : project s = none) : (Transit.reader d).test s = false := by
  rcases s with ⟨_|(_|k),a,b⟩ <;> cases a <;> cases b <;> simp_all [project,Transit.reader]

lemma dead_next (hs : project s = none) (p : ℕ) (a : Option ℕ) :
    project (Transit.update d s p a).1 = none := by
  rcases s with ⟨_|(_|k),a,b⟩ <;> cases a <;> cases b <;>
    simp_all [project,Transit.update]
  cases hr : locate d ⟨k.val.1,a,k.val.2⟩ with
  | none => rfl
  | some r => cases he : r.2.output <;> simp [Transit.react,Transit.record,he]

def machine (d : Desc) : Reader (Q d) where
  update q p a :=
    let u := Transit.update d (embed q) p a
    (project u.1,u.2)
  test q := (Transit.reader d).test (embed q)
  right q p a := (Transit.short_step d (embed q) p a).1
  left q p a := (Transit.short_step d (embed q) p a).2

lemma bounded (d : Desc) (x : List ℕ) : (machine d).bounded x :=
  fun q p hp => Transit.safe_clock d x (embed q) p hp

lemma rejected (x : List ℕ) (d : Desc) (t p : ℕ) :
    (machine d).run x t none p = false := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih


/-- Agreement at every clock value. Dead states need not preserve
the old head motion since their tests are permanently false. -/
theorem projection (x : List ℕ) (t p : ℕ) (hs : s.2 ≠ (true,true)) :
    (machine d).run x t (project s) p = (Transit.reader d).run x t s p := by
  induction t generalizing s p with
  | zero =>
    by_cases he : project s = none
    · rw [he,rejected,Reader.run,dead_test he]
    change (Transit.reader d).test (embed (project s)) = _
    rw [live_embed hs he]
    rfl
  | succ t ih =>
    have hv := valid_next hs p (inputSymbol x p)
    by_cases he : project s = none
    · rw [he,rejected,Reader.run,dead_test he,Bool.false_or]
      change false = (Transit.reader d).run x t (Transit.update d s p (inputSymbol x p)).1 _
      rw [← ih _ hv,dead_next he,rejected]
    rw [Reader.run,Reader.run]
    simp only [Reader.next,machine,live_embed hs he]
    exact congrArg ((Transit.reader d).test s || ·) (ih _ hv)

theorem simulate_exact (hl : limited d) (x : List ℕ) (t : ℕ) :
    (machine d).run x t (project (Transit.start d)) 1 = true ↔ Accepts d x t := by
  rw [projection x t 1 (by simp [Transit.start,Transit.code,Transit.flag])]
  exact Transit.simulate_exact hl x t

lemma tests {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i)) (hm : span b 0 ≤ m) :
    (machine (descAt i)).Tests (project (Transit.start (descAt i))) b
      (Ladner.clock i (span b 0)) := by
  intro a c
  rw [simulate_exact hl]
  have hh := matched h (w:=sample 0 a c) ((sample_length ..).le.trans hm)
  rw [sample_length] at hh
  exact hh.trans (sample_sat ..)

theorem compact_limit {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    2^b ≤ Reader.untimed (2*(pool (descAt i)).card+3) := by
  rw [← states] at ht ⊢
  exact (machine (descAt i)).limit _ (tests h hl hm) (bounded _) ht

theorem saturated {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : Fintype.card (State (descAt i)) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    2^b ≤ Reader.untimed (2*((pool (descAt i)).card+2)+1) := by
  have hc : 2*(pool (descAt i)).card+3 ≤ Fintype.card (State (descAt i)) := by
    rw [Transit.states]
    omega
  exact (compact_limit h hl hm ((Nat.mul_le_mul_right _ hc).trans ht)).trans (Reader.mono (by omega))

/-! ## A cut report for both output histories at once -/

abbrev active (k : ↥(pool d)) (a : Bool) : Q d := some (some (some (k,a)))

def moving : Q d → Bool
  | some (some (some _)) => true
  | _ => false

def seat (p r : ℕ) (q : Q d) := if moving q then r else p

/-- No terminal configuration will subsequently inspect its head.
Keep its head on the reporting side whenever it is entered. -/
def hold (d : Desc) : Reader (Q d) where
  update q p a :=
    let u := (machine d).update q p a
    (u.1,seat p u.2 u.1)
  test := (machine d).test
  right q p a := by
    dsimp only [seat]
    split
    · exact (machine d).right q p a
    omega
  left q p a := by
    dsimp only [seat]
    split
    · exact (machine d).left q p a
    omega

lemma hold_bounded (d : Desc) (x : List ℕ) : (hold d).bounded x := by
  intro q p hp
  change seat p ((machine d).next x q p).2 ((machine d).next x q p).1 ≤ _
  unfold seat
  split
  · exact bounded d x q p hp
  exact hp

lemma seated (x : List ℕ) (t p r : ℕ) (q : Q d) :
    (machine d).run x t q (seat p r q) = (machine d).run x t q r := by
  rcases q with _|(_|(_|⟨k,b⟩))
  · rw [rejected,rejected]
  · cases t <;> rfl
  · cases t with
    | zero => rfl
    | succ t => cases t <;> rfl
  rfl

lemma hold_same (x : List ℕ) (t p : ℕ) (q : Q d) :
    (hold d).run x t q p = (machine d).run x t q p := by
  induction t generalizing q p with
  | zero => rfl
  | succ t ih =>
    rw [Reader.run,Reader.run]
    simp only [ih]
    simp only [Reader.next,hold,seated]

abbrev Reply (d : Desc) := Option (Option (Q d))

def report (x : List ℕ) (t : ℕ) (q : Q d) (p : ℕ) : Reply d :=
  ((hold d).visit x t q p).map Prod.snd

lemma report_exit (t : ℕ) (q : Q d) (hp : x.length < p) :
    report x t q p = some (some q) := by
  cases t <;> simp [report,Reader.visit,hp]

lemma report_step {q : Q d} (hp : p ≤ x.length) (hn : (hold d).test q = false) :
    report x (t+1) q p =
      report x t ((hold d).next x q p).1 ((hold d).next x q p).2 := by
  simp only [report,Reader.visit,ite_eq_right (Nat.not_lt.mpr hp),hn,Bool.false_eq_true,
    ite_false,Reader.delay,Option.map_map]
  rfl

lemma report_zero {q : Q d} (hp : p ≤ x.length) (hn : (hold d).test q = false) :
    report x 0 q p = none := by
  simp [report,Reader.visit,Nat.not_lt.mpr hp,hn]

lemma report_dead (d : Desc) (t : ℕ) (hp : p ≤ x.length) :
    report x t (none : Q d) p = none := by
  induction t with
  | zero => exact report_zero hp rfl
  | succ t ih =>
    rw [report_step hp rfl]
    exact ih

lemma report_won (d : Desc) (t : ℕ) (hp : p ≤ x.length) :
    report x t (some none : Q d) p = some none := by
  cases t <;> simp [report,Reader.visit,Nat.not_lt.mpr hp,
    show (hold d).test (some none) = true from rfl]

lemma report_late (d : Desc) (t : ℕ) (hp : p ≤ x.length) :
    report x t (some (some none) : Q d) p = if t=0 then none else some none := by
  cases t with
  | zero => exact report_zero hp rfl
  | succ t =>
    rw [report_step hp rfl]
    exact report_won d t hp


/-- No viable outcome, local success for exactly one initial flag,
or a live exit recording the target and whether the segment wrote 1. -/
abbrev Mark (d : Desc) := Option (Option ↥(pool d) × Bool)

def decode : Mark d → Bool → Reply d
  | none, _ => none
  | some (none,b), a => if a=b then some none else none
  | some (some k,false), a => some (some (active k a))
  | some (some k,true), a => if a then none else some (some (active k true))

/-- Prepending a write of 1 consumes the remaining output allowance. -/
def paid : Mark d → Mark d
  | some (none,true) => some (none,false)
  | some (some k,false) => some (some k,true)
  | _ => none

lemma paid_false (m : Mark d) : decode (paid m) false = decode m true := by
  rcases m with _|⟨_|k,_|_⟩ <;> rfl

lemma paid_true (m : Mark d) : decode (paid m) true = none := by
  rcases m with _|⟨_|k,_|_⟩ <;> rfl

def bit (s : Signal d) (a : Bool) := project (s,(!a,a))

lemma bit_active (k : ↥(pool d)) (a : Bool) : bit (some (some k)) a = active k a := by
  cases a <;> rfl

lemma active_step (x : List ℕ) (k : ↥(pool d)) (p : ℕ) :
    ∃ (s : Signal d) (o : Option ℕ) (r : ℕ), ∀ a : Bool,
      (machine d).next x (active k a) p =
        (project (s,Transit.record (!a,a) o),r) := by
  let key : Key := ⟨k.val.1,inputSymbol x p,k.val.2⟩
  cases he : locate d key with
  | none =>
    refine ⟨none,none,p,fun a => ?_⟩
    unfold key at he
    simp only [Reader.next,machine,active,embed,Transit.update,he]
    rfl
  | some e =>
    refine ⟨Transit.pack d e.2.state (Transit.visible k.val.2 e.2.workTapes),
      e.2.output,moveInput p (inputSymbol x p) e.2.inputTape,fun a => ?_⟩
    unfold key at he
    simp only [Reader.next,machine,active,embed,Transit.update,he]
    rfl

/-- Follow either side of a cut, stopping on exit, acceptance, or expiry. -/
def path (x : List ℕ) (side : ℕ → Prop) : ℕ → Q d → ℕ → Reply d
  | 0,q,p => if side p then if (hold d).test q then some none else none else some (some q)
  | t+1,q,p =>
    if side p then
      if (hold d).test q then some none
      else path x side t ((hold d).next x q p).1 ((hold d).next x q p).2
    else some (some q)

variable {side : ℕ → Prop}

lemma path_exit (t : ℕ) (q : Q d) (hp : ¬side p) :
    path x side t q p = some (some q) := by
  cases t <;> simp [path,hp]

lemma path_win (t : ℕ) (q : Q d) (hp : side p) (hn : (hold d).test q = true) :
    path x side t q p = some none := by
  cases t <;> simp [path,hp,hn]

lemma path_step {q : Q d} (hp : side p) (hn : (hold d).test q = false) :
    path x side (t+1) q p =
      path x side t ((hold d).next x q p).1 ((hold d).next x q p).2 := by
  simp [path,hp,hn]

lemma path_zero {q : Q d} (hp : side p) (hn : (hold d).test q = false) :
    path x side 0 q p = none := by
  simp [path,hp,hn]

lemma path_dead (d : Desc) (t : ℕ) (hp : side p) :
    path x side t (none : Q d) p = none := by
  induction t with
  | zero => exact path_zero hp rfl
  | succ t ih =>
    rw [path_step hp rfl]
    exact ih

lemma path_won (d : Desc) (t : ℕ) (hp : side p) :
    path x side t (some none : Q d) p = some none :=
  path_win _ _ hp rfl

lemma path_late (d : Desc) (t : ℕ) (hp : side p) :
    path x side t (some (some none) : Q d) p = if t=0 then none else some none := by
  cases t with
  | zero => exact path_zero hp rfl
  | succ t =>
    rw [path_step hp rfl]
    exact path_won d t hp

lemma report_path (x : List ℕ) (t : ℕ) (q : Q d) (p : ℕ) :
    report x t q p = path x (fun i => i ≤ x.length) t q p := by
  induction t generalizing p q with
  | zero =>
    rcases le_or_gt p x.length with hp|hp
    · simp [report,Reader.visit,path,hp,Nat.not_lt.mpr hp]
    rw [report_exit _ _ hp,path_exit (side:=fun i => i ≤ x.length) _ _ (Nat.not_le.mpr hp)]
  | succ t ih =>
    rcases le_or_gt p x.length with hp|hp
    · cases he : (hold d).test q with
      | false =>
        rw [report_step hp he,path_step (side:=fun i => i ≤ x.length) hp he,ih]
      | true => simp [report,Reader.visit,path,hp,Nat.not_lt.mpr hp,he]
    rw [report_exit _ _ hp,path_exit (side:=fun i => i ≤ x.length) _ _ (Nat.not_le.mpr hp)]

def synced (d : Desc) (x : List ℕ) (side : ℕ → Prop) (t : ℕ) :=
  ∀ (k : ↥(pool d)) (p : ℕ), ∃ m : Mark d,
    ∀ a, path x side t (active k a) p = decode m a

lemma synced_signal (h : synced d x side t) (hp : side p) (s : Signal d) (r : ℕ) :
    ∃ m : Mark d, ∀ a, path x side t (bit s a) (seat p r (bit s a)) = decode m a := by
  rcases s with _|(_|k)
  · refine ⟨some (none,true),?_⟩
    rintro (_|_)
    · exact path_dead d t hp
    exact path_won d t hp
  · refine ⟨if t=0 then none else some (none,true),?_⟩
    rintro (_|_) <;> cases t with
    | zero => exact path_zero hp rfl
    | succ t =>
      first | exact path_dead d (t+1) hp | exact path_late d (t+1) hp
  simp only [bit_active]
  exact h k r


/-- A single mark determines the two return values for a given
source. Until the first write, both histories follow the same path.
With a write, at most one history remains viable. -/
theorem simultaneous_path (d : Desc) (x : List ℕ) (side : ℕ → Prop) (t : ℕ) : synced d x side t := by
  induction t with
  | zero =>
    intro k p
    by_cases hp : side p
    · exact ⟨none,fun _ => path_zero hp rfl⟩
    exact ⟨some (some k,false),fun _ => path_exit _ _ hp⟩
  | succ t ih =>
    intro k p
    by_cases hp : side p
    · obtain ⟨s,o,r,he⟩ := active_step x k p
      obtain ⟨m,hm⟩ := synced_signal ih hp s r
      let u (a : Bool) := project (s,Transit.record (!a,a) o)
      have hstep (a : Bool) :
          path x side (t+1) (active k a) p = path x side t (u a) (seat p r (u a)) := by
        rw [path_step hp rfl]
        have hh : (hold d).next x (active k a) p = (u a,seat p r (u a)) := by
          change (((machine d).next x (active k a) p).1,
            seat p ((machine d).next x (active k a) p).2
              ((machine d).next x (active k a) p).1) = _
          rw [he]
        rw [hh]
      cases o with
      | none => exact ⟨m,fun a => (hstep a).trans (hm a)⟩
      | some v =>
        by_cases hv : v=1
        · subst v
          refine ⟨paid m,fun a => ?_⟩
          rw [hstep]
          cases a
          · rw [paid_false]
            exact hm true
          rw [paid_true]
          exact path_dead d t hp
        refine ⟨none,fun a => ?_⟩
        rw [hstep]
        have hu : u a = none := by simp [u,Transit.record,hv,project]
        rw [hu]
        exact path_dead d t hp
    exact ⟨some (some k,false),fun _ => path_exit _ _ hp⟩

def paired (d : Desc) (x : List ℕ) (t : ℕ) :=
  ∀ (k : ↥(pool d)) (p : ℕ), ∃ m : Mark d,
    ∀ a, report x t (active k a) p = decode m a

theorem simultaneous (d : Desc) (x : List ℕ) (t : ℕ) : paired d x t := by
  intro k p
  obtain ⟨m,hm⟩ := simultaneous_path d x (fun i => i ≤ x.length) t k p
  exact ⟨m,fun a => (report_path ..).trans (hm a)⟩

def dispatch (t : ℕ) (f : ↥(pool d) → Mark d) : Q d → Reply d
  | none => none
  | some none => some none
  | some (some none) => if t=0 then none else some none
  | some (some (some (k,a))) => decode (f k) a

lemma dispatch_all (d : Desc) (t : ℕ) (hp : p ≤ x.length) :
    ∃ f : ↥(pool d) → Mark d, ∀ q, report x t q p = dispatch t f q := by
  choose f hf using fun k => simultaneous d x t k p
  refine ⟨f,?_⟩
  rintro (_|(_|(_|⟨k,a⟩)))
  · exact report_dead d t hp
  · exact report_won d t hp
  · exact report_late d t hp
  exact hf k a

lemma dispatch_one (t : ℕ) (q : Q d) (hp : p ≤ x.length) :
    ∃ m : Mark d, report x t q p = dispatch t (fun _ => m) q := by
  obtain ⟨f,hf⟩ := dispatch_all d t hp
  rw [hf]
  rcases q with _|(_|(_|⟨k,a⟩))
  · exact ⟨none,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨f k,rfl⟩


abbrev Form (d : Desc) := Mark d × (↥(pool d) → Mark d)

def unfoldForm (T : ℕ) (q : Q d) (f : Form d) : Reader.Sheet (Q d) :=
  (dispatch T (fun _ => f.1) q,dispatch T f.2)

lemma form_exists (T : ℕ) (q : Q d) (hx : 1 ≤ x.length) :
    ∃ f : Form d, (hold d).sheet T q x = unfoldForm T q f := by
  obtain ⟨m,hm⟩ := dispatch_one T q hx
  obtain ⟨g,hg⟩ := dispatch_all d T (le_refl x.length)
  exact ⟨(m,g),Prod.ext hm (funext hg)⟩

lemma marks (d : Desc) : Fintype.card (Mark d) = 2*(pool d).card+3 := by
  simp [Mark]
  omega

lemma forms (d : Desc) : Fintype.card (Form d) =
    (2*(pool d).card+3)^((pool d).card+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,marks,pow_succ,mul_comm]

lemma column_bound (q : Q d) (h : (hold d).Tests q b T)
    (ht : (2*(pool d).card+3)*(span b 0+2) ≤ T) :
    2^b ≤ (2*(pool d).card+3)^((pool d).card+1) := by
  rw [← states] at ht
  have hh := (hold d).columns q h (hold_bounded d) ht
  have hs (i : Name b) : 1 ≤ (Reader.first i).length := by simp [Reader.first]
  choose f hf using fun i : Name b => form_exists T q (hs i)
  have hi : Function.Injective f := by
    intro i j he
    apply hh
    exact (hf i).trans ((congrArg (unfoldForm T q) he).trans (hf j).symm)
  simpa only [Name,Fintype.card_fin,forms] using Fintype.card_le_of_injective _ hi

theorem paired_limit {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    2^b ≤ (2*(pool (descAt i)).card+3)^((pool (descAt i)).card+1) := by
  refine column_bound (project (Transit.start (descAt i))) ?_ ht
  intro a c
  rw [hold_same]
  exact tests h hl hm a c

/-! ## Directional restrictions at a cut between equal symbols -/

/-- The source and the symbol determine the destination and direction
independently of the output history. -/
def drive (d : Desc) (α : Option ℕ) (k : ↥(pool d)) : Signal d × SignType :=
  match locate d ⟨k.val.1,α,k.val.2⟩ with
  | none => (none,.zero)
  | some e => (Transit.pack d e.2.state (Transit.visible k.val.2 e.2.workTapes),e.2.inputTape)

lemma drive_eq (d : Desc) (α : Option ℕ) (k : ↥(pool d)) (p : ℕ) (a : Bool) :
    let u := Transit.update d (embed (active k a)) p α
    u.1.1 = (drive d α k).1 ∧ u.2 = moveInput p α (drive d α k).2 := by
  simp only [Transit.update,embed,drive]
  cases locate d ⟨k.val.1,α,k.val.2⟩ <;> exact ⟨rfl,rfl⟩

lemma projected_live {s : State d} (hs : moving (project s) = true) :
    ∃ l a, project s = active l a ∧ s.1 = some (some l) := by
  rcases s with ⟨_|(_|k),a,b⟩ <;> cases a <;> cases b <;>
    simp_all [project,moving,active]

variable {α : Option ℕ} {q : Q d}

theorem moved (hn : ((hold d).update q p α).2 ≠ p) :
    ∃ k l a, ((hold d).update q p α).1 = active l a ∧
      (drive d α k).1 = some (some l) ∧
      ((hold d).update q p α).2 = moveInput p α (drive d α k).2 := by
  rcases q with _|(_|(_|⟨k,a⟩))
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  let s := Transit.update d (embed (active k a)) p α
  change seat p s.2 (project s.1) ≠ p at hn
  have hv : moving (project s.1) = true := by
    unfold seat at hn
    split at hn
    · assumption
    exact (hn rfl).elim
  obtain ⟨l,b,he,hl⟩ := projected_live hv
  obtain ⟨hu,hm⟩ := drive_eq d α k p a
  refine ⟨k,l,b,he,hu.symm.trans hl,?_⟩
  change seat p s.2 (project s.1) = _
  rwa [seat,ite_eq_left hv]

def sources (d : Desc) (α : Option ℕ) (m : SignType) : Finset ↥(pool d) :=
  univ.filter fun k => (drive d α k).2 = m

def targets (d : Desc) (α : Option ℕ) (m : SignType) : Finset ↥(pool d) :=
  univ.filter fun l => some (some l) ∈ (sources d α m).image (fun k => (drive d α k).1)

lemma target_count (d : Desc) (α : Option ℕ) (m : SignType) :
    (targets d α m).card ≤ (sources d α m).card := by
  have hm : Set.MapsTo (fun l : ↥(pool d) => some (some l)) (↑(targets d α m) : Set ↥(pool d))
      ↑((sources d α m).image (fun k => (drive d α k).1)) := by
    intro l hl
    exact (mem_filter.mp hl).2
  exact (card_le_card_of_injOn _ hm (fun _ _ _ _ h => Option.some.inj (Option.some.inj h))).trans
    card_image_le

lemma direction_cost (d : Desc) (α : Option ℕ) :
    (targets d α .neg).card + (targets d α .pos).card ≤ (pool d).card := by
  have hh : Disjoint (sources d α .neg) (sources d α .pos) := by
    refine disjoint_left.mpr fun k hm hp => ?_
    have h := (mem_filter.mp hm).2.symm.trans (mem_filter.mp hp).2
    contradiction
  refine (Nat.add_le_add (target_count _ _ _) (target_count _ _ _)).trans ?_
  rw [← card_union_of_disjoint hh]
  simpa using card_le_univ (sources d α .neg ∪ sources d α .pos)


lemma move_right (ht : ((hold d).update q p α).2 = p+1) :
    ∃ l ∈ targets d α .pos, ∃ a, ((hold d).update q p α).1 = active l a := by
  obtain ⟨k,l,a,he,hk,hr⟩ := moved (q:=q) (α:=α) (p:=p) (by omega)
  have hm : (drive d α k).2 = .pos := by
    cases h : (drive d α k).2 <;> simp [h,moveInput] at hr ⊢ <;> omega
  exact ⟨l,mem_filter.mpr ⟨mem_univ _,mem_image.mpr
    ⟨k,mem_filter.mpr ⟨mem_univ _,hm⟩,hk⟩⟩,a,he⟩

lemma move_left (ht : ((hold d).update q (p+1) α).2 = p) :
    ∃ l ∈ targets d α .neg, ∃ a, ((hold d).update q (p+1) α).1 = active l a := by
  obtain ⟨k,l,a,he,hk,hr⟩ := moved (q:=q) (α:=α) (p:=p+1) (by omega)
  have hm : (drive d α k).2 = .neg := by
    cases h : (drive d α k).2 <;> simp [h,moveInput] at hr ⊢ <;> first | omega | split_ifs at hr <;> omega
  exact ⟨l,mem_filter.mpr ⟨mem_univ _,mem_image.mpr
    ⟨k,mem_filter.mpr ⟨mem_univ _,hm⟩,hk⟩⟩,a,he⟩

lemma report_right {l : ↥(pool d)} {a : Bool} (hp : p ≤ x.length)
    (hα : inputSymbol x x.length = α)
    (h : report x t q p = some (some (active l a))) : l ∈ targets d α .pos := by
  induction t generalizing p q with
  | zero =>
    simp only [report,Reader.visit,ite_eq_right (Nat.not_lt.mpr hp)] at h
    split at h <;> simp at h
  | succ t ih =>
    have hn : (hold d).test q = false := by
      by_contra! hh
      have he : (hold d).test q = true := Bool.eq_true_of_not_eq_false hh
      simp [report,Reader.visit,Nat.not_lt.mpr hp,he] at h
    rw [report_step hp hn] at h
    have ht := (hold d).right q p (inputSymbol x p)
    change ((hold d).next x q p).2 ≤ p+1 at ht
    rcases le_or_gt ((hold d).next x q p).2 x.length with hi|hi
    · exact ih hi h
    rw [report_exit _ _ hi] at h
    have hq : ((hold d).next x q p).1 = active l a := Option.some.inj (Option.some.inj h)
    have hp' : p = x.length := by omega
    have hs : ((hold d).next x q p).2 = p+1 := by omega
    rw [Reader.next,hp',hα] at hq hs
    obtain ⟨l',hl,b,hb⟩ := move_right hs
    have he : l'=l := congrArg Prod.fst
      (Option.some.inj (Option.some.inj (Option.some.inj (hb.symm.trans hq))))
    exact he ▸ hl


abbrev MarkOn (U : Finset ↥(pool d)) := Option (Option ↥U × Bool)

def forget (U : Finset ↥(pool d)) : MarkOn U → Mark d
  | none => none
  | some (none,a) => some (none,a)
  | some (some k,a) => some (some k.val,a)

lemma marks_on (U : Finset ↥(pool d)) : Fintype.card (MarkOn U) = 2*U.card+3 := by
  simp [MarkOn]
  omega

lemma local_marks (d : Desc) (t : ℕ) (hp : p ≤ x.length) (hα : inputSymbol x x.length = α)
    (k : ↥(pool d)) :
    ∃ m : MarkOn (targets d α .pos),
      ∀ a, report x t (active k a) p = decode (forget _ m) a := by
  obtain ⟨m,hm⟩ := simultaneous d x t k p
  rcases m with _|⟨_|l,b⟩
  · exact ⟨none,hm⟩
  · exact ⟨some (none,b),hm⟩
  have hl : l ∈ targets d α .pos := by
    apply report_right (q:=active k false) (t:=t) (a:=b) hp hα
    cases b <;> exact hm false
  exact ⟨some (some ⟨l,hl⟩,b),hm⟩

abbrev Card (d : Desc) (α : Option ℕ) :=
  MarkOn (targets d α .pos) × (↥(targets d α .neg) → MarkOn (targets d α .pos))

def describes (x : List ℕ) (T : ℕ) (q : Q d) (f : Card d α) :=
  report x T q 1 = dispatch T (fun _ => forget _ f.1) q ∧
    ∀ k : ↥(targets d α .neg), ∀ a,
      report x T (active k.val a) x.length = decode (forget _ (f.2 k)) a

lemma describe (T : ℕ) (q : Q d) (hx : 1 ≤ x.length) (hα : inputSymbol x x.length = α) :
    ∃ f : Card d α, describes x T q f := by
  choose g hg using fun k : ↥(targets d α .neg) =>
    local_marks d T (le_refl x.length) hα k.val
  rcases q with _|(_|(_|⟨k,a⟩))
  · exact ⟨(none,g),report_dead d T hx,hg⟩
  · exact ⟨(none,g),report_won d T hx,hg⟩
  · exact ⟨(none,g),report_late d T hx,hg⟩
  obtain ⟨m,hm⟩ := local_marks d T hx hα k
  exact ⟨(m,g),hm a,hg⟩

lemma card_size (d : Desc) (α : Option ℕ) : Fintype.card (Card d α) =
    (2*(targets d α .pos).card+3)^((targets d α .neg).card+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,marks_on,pow_succ,mul_comm]

/-- The first two bits of the second unit are fixed equal markers. -/
lemma tail_marker (j : Name b) :
    Reader.last j = eBit true :: eBit true :: (Reader.last j).drop 2 := by
  simp only [Reader.last,Catalog.Split.tail,Catalog.Split.atom,encCNF,encList_cons,
    encList_nil,List.append_nil,Encoding.encProd_apply]
  cases encNat (Catalog.Split.number j) <;> rfl


def leftWord (i : Name b) := Reader.first i ++ [eBit true]
def rightWord (j : Name b) := eBit true :: (Reader.last j).drop 2

theorem cut_eq (i j : Name b) :
    (sample 0 i j).map eBit = leftWord i ++ rightWord j := by
  rw [Reader.split,leftWord,rightWord,List.append_assoc]
  exact congrArg (Reader.first i ++ ·) (tail_marker j)

theorem cut_length (i j : Name b) :
    (leftWord i ++ rightWord j).length = span b 0 := by
  rw [← cut_eq,List.length_map,sample_length]

lemma end_symbol (i : Name b) : inputSymbol (leftWord i) (leftWord i).length = some (eBit true) := by
  simp only [leftWord,List.length_append,List.length_singleton,inputSymbol,Nat.add_one_ne_zero,
    ite_false,Nat.add_sub_cancel,List.drop_left,List.head?_cons]

def entrance (α : Option ℕ) (q₀ : Q d) (n : ℕ) (q : Q d) (p : ℕ) :=
  (p=1 ∧ q=q₀) ∨ n < p ∨
    (p=n ∧ ∃ k ∈ targets d α .neg, ∃ a, q=active k a)

lemma from_right (q₀ q : Q d) (hp : x.length < p) (hα : z.head? = α) :
    entrance α q₀ x.length ((hold d).next (x++z) q p).1 ((hold d).next (x++z) q p).2 := by
  have hh := (hold d).left q p (inputSymbol (x++z) p)
  change p ≤ ((hold d).next (x++z) q p).2+1 at hh
  rcases lt_or_ge x.length ((hold d).next (x++z) q p).2 with he|he
  · exact .inr (.inl he)
  have hb : p=x.length+1 := by omega
  have hm : ((hold d).next (x++z) q p).2=x.length := by omega
  refine .inr (.inr ⟨hm,?_⟩)
  subst p
  have ht : inputSymbol (x++z) (x.length+1) = α := by
    simp only [inputSymbol,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,List.drop_left,hα]
  rw [Reader.next,ht] at hm ⊢
  exact move_left hm

variable {q₀ : Q d} {f : Card d α}

lemma ticket_hit (h₁ : describes x T q₀ f) (h₂ : describes y T q₀ f)
    (hx : x.length = y.length) (hp : entrance α q₀ x.length q p)
    (hb : p ≤ x.length) {e : Option (Q d)}
    (h : (hold d).visit x T q p = some (t,e)) :
    ∃ u, (hold d).visit y T q p = some (u,e) := by
  have he : report x T q p = report y T q p := by
    rcases hp with ⟨rfl,rfl⟩|hh|⟨rfl,k,hk,a,rfl⟩
    · exact h₁.1.trans h₂.1.symm
    · omega
    rw [h₁.2 ⟨k,hk⟩ a,hx,h₂.2 ⟨k,hk⟩ a]
  rw [report,report,h,Option.map_some] at he
  obtain ⟨⟨s,e'⟩,hs,rfl⟩ := Option.map_eq_some_iff.mp he.symm
  exact ⟨s,hs⟩


/-- A splice only needs the start report and reentries that can
really be reached by a transition on the first symbol of the suffix. -/
theorem cross_splice (h₁ : describes x T q₀ f) (h₂ : describes y T q₀ f)
    (hx : x.length = y.length) (hα : z.head? = α)
    (ht : t ≤ T) (hp : entrance α q₀ x.length q p)
    (h : (hold d).run (x++z) t q p = true) :
    (hold d).success (y++z) q p := by
  induction t using Nat.strong_induction_on generalizing q p with
  | ind t ih =>
    by_cases hb : p ≤ x.length
    · have hd {s : ℕ} {e : Option (Q d)} (h : (hold d).visit x T q p = some (s,e)) :=
        ticket_hit h₁ h₂ hx hp hb h
      rw [(hold d).exit x z T t ht q p (by omega)] at h
      rcases hv : (hold d).visit x T q p with _|⟨s,_|a⟩
      · rw [hv,Reader.resolve] at h
        contradiction
      · obtain ⟨u,hu⟩ := hd hv
        exact (hold d).rejoin (by omega) hu trivial
      have hs := (hold d).paid hb hv
      obtain ⟨u,hu⟩ := hd hv
      apply (hold d).rejoin (by omega) hu
      rw [hv,Reader.resolve] at h
      split at h
      · rw [Reader.continues,←hx]
        exact ih _ (by omega) (by omega) (.inr (.inl (Nat.lt_succ_self _))) h
      contradiction
    cases t with
    | zero => exact ⟨0,h⟩
    | succ t =>
      have ha := (hold d).after (z:=z) (q:=q) hx (Nat.lt_of_not_ge hb)
      have hu := from_right q₀ q (Nat.lt_of_not_ge hb) hα
      rw [ha] at hu
      simp only [Reader.run,Bool.or_eq_true,ha] at h
      rcases h with h|h
      · exact ⟨0,h⟩
      exact (hold d).earlier (ih t (by omega) (by omega) hu h)

structure Cut (b : ℕ) (α : Option ℕ) where
  left : Name b → List ℕ
  right : Name b → List ℕ
  start : ∀ i, 1 ≤ (left i).length
  joins : ∀ i j, (sample 0 i j).map eBit = left i ++ right j
  ends : ∀ i, inputSymbol (left i) (left i).length = α
  begins : ∀ j, (right j).head? = α

lemma Cut.size (u : Cut b α) (i j : Name b) :
    (u.left i ++ u.right j).length = span b 0 := by
  rw [← u.joins,List.length_map,sample_length]

lemma Cut.common (u : Cut b α) (i j : Name b) :
    (u.left i).length = (u.left j).length := by
  have hh := (u.size i j).trans (u.size j j).symm
  simpa only [List.length_append,Nat.add_right_cancel_iff] using hh

def high (b : ℕ) : Cut b (some (eBit true)) where
  left := leftWord
  right := rightWord
  start i := by simp [leftWord]
  joins := cut_eq
  ends := end_symbol
  begins _ := rfl

theorem cut_forward (u : Cut b α) (q : Q d) (h : (hold d).Tests q b T)
    (ht : (2*(pool d).card+3)*(span b 0+2) ≤ T) :
    2^b ≤ (2*(targets d α .pos).card+3)^
      ((targets d α .neg).card+1) := by
  rw [← states] at ht
  have hs (i : Name b) : 1 ≤ (u.left i).length := u.start i
  choose f hf using fun i : Name b => describe T q (hs i) (u.ends i)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hh : (u.left i).length = (u.left j).length := u.common i j
    have ha := (h i j).mpr hn
    rw [u.joins] at ha
    have hv := hf i
    rw [he] at hv
    obtain ⟨s,hu⟩ := cross_splice hv (hf j) hh (z:=u.right j) (u.begins j) (le_refl T)
      (.inl ⟨rfl,rfl⟩) ha
    have hc := (hold d).shorten (hold_bounded _ _) (Nat.le_add_left _ _)
      (T:=T) (by rwa [u.size]) hu
    rw [←u.joins] at hc
    exact (h j j).mp hc rfl
  simpa only [Name,Fintype.card_fin,card_size] using Fintype.card_le_of_injective _ hi

theorem directional_count (q : Q d) (h : (hold d).Tests q b T)
    (ht : (2*(pool d).card+3)*(span b 0+2) ≤ T) :
    2^b ≤ (2*(targets d (some (eBit true)) .pos).card+3)^
      ((targets d (some (eBit true)) .neg).card+1) := by
  exact cut_forward (high b) q h ht

theorem directional_limit {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    ∃ l r : ℕ, l+r ≤ (pool (descAt i)).card ∧ 2^b ≤ (2*r+3)^(l+1) := by
  refine ⟨_,_,direction_cost (descAt i) (some (eBit true)),
    directional_count (project (Transit.start (descAt i))) ?_ ht⟩
  intro a c
  rw [hold_same]
  exact tests h hl hm a c

/-! ## Symmetric counting from the right -/

variable {n : ℕ} {w : List ℕ}

lemma path_after (hx : x.length = y.length) (t : ℕ) (q : Q d) (p : ℕ) :
    path (x++z) (x.length < ·) t q p = path (y++z) (x.length < ·) t q p := by
  induction t generalizing q p with
  | zero => simp only [path]
  | succ t ih =>
    by_cases hp : x.length < p
    · simp only [path,(hold d).after (z:=z) (q:=q) hx hp,ih,hp,ite_true]
    simp [path,hp]

lemma path_left {l : ↥(pool d)} {a : Bool} (hp : x.length < p)
    (hα : z.head? = α)
    (h : path (x++z) (x.length < ·) t q p = some (some (active l a))) :
    l ∈ targets d α .neg := by
  induction t generalizing p q with
  | zero =>
    simp only [path,ite_eq_left hp] at h
    split at h <;> simp at h
  | succ t ih =>
    have hn : (hold d).test q = false := by
      by_contra! hh
      have he : (hold d).test q = true := Bool.eq_true_of_not_eq_false hh
      simp [path,hp,he] at h
    rw [path_step hp hn] at h
    rcases lt_or_ge x.length ((hold d).next (x++z) q p).2 with hi|hi
    · exact ih hi h
    rw [path_exit _ _ (Nat.not_lt.mpr hi)] at h
    have hq : ((hold d).next (x++z) q p).1 = active l a := Option.some.inj (Option.some.inj h)
    have hh := (hold d).left q p (inputSymbol (x++z) p)
    change p ≤ ((hold d).next (x++z) q p).2+1 at hh
    have hb : p=x.length+1 := by omega
    have hm : ((hold d).next (x++z) q p).2=x.length := by omega
    subst p
    have ht : inputSymbol (x++z) (x.length+1) = α := by
      simp only [inputSymbol,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,List.drop_left,hα]
    rw [Reader.next,ht] at hm hq
    obtain ⟨l',hl,b,hb⟩ := move_left hm
    have he : l'=l := congrArg Prod.fst
      (Option.some.inj (Option.some.inj (Option.some.inj (hb.symm.trans hq))))
    exact he ▸ hl

lemma return_marks (d : Desc) (t : ℕ) (hp : x.length < p) (hα : z.head? = α)
    (k : ↥(pool d)) :
    ∃ m : MarkOn (targets d α .neg),
      ∀ a, path (x++z) (x.length < ·) t (active k a) p = decode (forget _ m) a := by
  obtain ⟨m,hm⟩ := simultaneous_path d (x++z) (x.length < ·) t k p
  rcases m with _|⟨_|l,b⟩
  · exact ⟨none,hm⟩
  · exact ⟨some (none,b),hm⟩
  have hl : l ∈ targets d α .neg := by
    apply path_left (q:=active k false) (t:=t) (a:=b) hp hα
    cases b <;> exact hm false
  exact ⟨some (some ⟨l,hl⟩,b),hm⟩


lemma path_join (hp : n ≤ p) (h :
    path x (n < ·) T q p = some none ∨
    ∃ r, path x (n < ·) T q p = some (some r) ∧ (hold d).success x r n) :
    (hold d).success x q p := by
  induction T generalizing q p with
  | zero =>
    rcases eq_or_lt_of_le hp with rfl|hp
    · rw [path_exit _ _ (lt_irrefl _)] at h
      simpa using h
    cases hn : (hold d).test q with
    | false =>
      rw [path_zero hp hn] at h
      simp at h
    | true => exact ⟨0,hn⟩
  | succ T ih =>
    rcases eq_or_lt_of_le hp with rfl|hp
    · rw [path_exit _ _ (lt_irrefl _)] at h
      simpa using h
    cases hn : (hold d).test q with
    | true => exact ⟨0,hn⟩
    | false =>
      rw [path_step hp hn] at h
      have hh := (hold d).left q p (inputSymbol x p)
      change p ≤ ((hold d).next x q p).2+1 at hh
      exact (hold d).earlier (ih (by omega) h)

lemma path_hit (hp : n < p) (ht : t ≤ T) (h : (hold d).run x t q p = true) :
    path x (n < ·) T q p = some none ∨
    ∃ r s, path x (n < ·) T q p = some (some r) ∧ s < t ∧
      (hold d).run x s r n = true := by
  induction t generalizing T q p with
  | zero => exact .inl (path_win _ _ hp h)
  | succ t ih =>
    simp only [Reader.run,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .inl (path_win _ _ hp h)
    cases hn : (hold d).test q with
    | true => exact .inl (path_win _ _ hp hn)
    | false =>
      cases T with
      | zero => omega
      | succ T =>
        rw [path_step hp hn]
        have hh := (hold d).left q p (inputSymbol x p)
        change p ≤ ((hold d).next x q p).2+1 at hh
        rcases lt_or_ge n ((hold d).next x q p).2 with he|he
        · rcases ih (T:=T) he (by omega) h with hw|⟨r,s,hr,hs,hh⟩
          · exact .inl hw
          exact .inr ⟨r,s,hr,by omega,hh⟩
        have hn' : ((hold d).next x q p).2 = n := by omega
        rw [hn'] at h ⊢
        exact .inr ⟨_,t,path_exit _ _ (lt_irrefl _),by omega,h⟩


def to_right (α : Option ℕ) (n : ℕ) (q : Q d) (p : ℕ) :=
  p ≤ n ∨ (p=n+1 ∧ ∃ k ∈ targets d α .pos, ∃ a, q=active k a)

lemma from_left (q : Q d) (hp : p ≤ x.length) (hα : inputSymbol x x.length = α) :
    to_right α x.length ((hold d).next x q p).1 ((hold d).next x q p).2 := by
  have hh := (hold d).right q p (inputSymbol x p)
  change ((hold d).next x q p).2 ≤ p+1 at hh
  rcases le_or_gt ((hold d).next x q p).2 x.length with he|he
  · exact .inl he
  have hb : p=x.length := by omega
  have hm : ((hold d).next x q p).2=x.length+1 := by omega
  refine .inr ⟨hm,?_⟩
  subst p
  rw [Reader.next,hα] at hm ⊢
  exact move_right hm

/-- Swapping suffixes requires matching only the reports at possible entries.
The return clock may change, so the target is eventual success. -/
theorem suffix_splice (hα : inputSymbol x x.length = α)
    (hs : ∀ k ∈ targets d α .pos, ∀ a,
      path (x++z) (x.length < ·) T (active k a) (x.length+1) =
      path (x++w) (x.length < ·) T (active k a) (x.length+1))
    (ht : t ≤ T) (hp : to_right α x.length q p)
    (h : (hold d).run (x++z) t q p = true) :
    (hold d).success (x++w) q p := by
  induction t using Nat.strong_induction_on generalizing q p with
  | ind t ih =>
    rcases hp with hp|⟨rfl,k,hk,a,rfl⟩
    · cases t with
      | zero => exact ⟨0,h⟩
      | succ t =>
        simp only [Reader.run,Bool.or_eq_true,(hold d).before x z hp] at h
        rcases h with h|h
        · exact ⟨0,h⟩
        apply (hold d).earlier
        rw [(hold d).before x w hp]
        exact ih _ (by omega) (by omega) (from_left q hp hα) h
    apply path_join (n:=x.length) (T:=T) (by omega)
    rw [←hs k hk a]
    rcases path_hit (Nat.lt_succ_self _) ht h with hn|⟨r,s,hr,hs,hh⟩
    · exact .inl hn
    exact .inr ⟨r,hr,ih s hs (by omega) (.inl le_rfl) hh⟩

abbrev Return (d : Desc) (α : Option ℕ) :=
  ↥(targets d α .pos) → MarkOn (targets d α .neg)

lemma return_size (d : Desc) (α : Option ℕ) : Fintype.card (Return d α) =
    (2*(targets d α .neg).card+3)^(targets d α .pos).card := by
  rw [Fintype.card_fun,Fintype.card_coe,marks_on]

lemma remember (d : Desc) (x : List ℕ) (T : ℕ) (hα : z.head? = α) :
    ∃ f : Return d α, ∀ k : ↥(targets d α .pos), ∀ a,
      path (x++z) (x.length < ·) T (active k.val a) (x.length+1) = decode (forget _ (f k)) a := by
  choose f hf using fun k : ↥(targets d α .pos) =>
    return_marks d T (x:=x) (Nat.lt_succ_self _) hα k.val
  exact ⟨f,hf⟩


theorem cut_reverse (u : Cut b α) (q : Q d) (h : (hold d).Tests q b T)
    (ht : (2*(pool d).card+3)*(span b 0+2) ≤ T) :
    2^b ≤ (2*(targets d α .neg).card+3)^(targets d α .pos).card := by
  rw [← states] at ht
  choose f hf using fun j : Name b => remember d (u.left j) T (u.begins j)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have ha := (h i j).mpr hn
    rw [u.joins] at ha
    have hs : ∀ k ∈ targets d α .pos, ∀ a,
        path (u.left i++u.right j) ((u.left i).length < ·) T (active k a) ((u.left i).length+1) =
        path (u.left i++u.right i) ((u.left i).length < ·) T (active k a) ((u.left i).length+1) := by
      intro k hk a
      rw [path_after (u.common i j),hf i ⟨k,hk⟩ a,he,u.common i j]
      exact hf j ⟨k,hk⟩ a
    obtain ⟨s,hu⟩ := suffix_splice (u.ends i) hs (le_refl T) (.inl (u.start i)) ha
    have hc := (hold d).shorten (hold_bounded _ _) (Nat.le_add_left _ _)
      (T:=T) (by rwa [u.size]) hu
    rw [←u.joins] at hc
    exact (h i i).mp hc rfl
  simpa only [Name,Fintype.card_fin,return_size] using Fintype.card_le_of_injective _ hi

theorem symmetric_limit {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    ∃ l r : ℕ, l+r ≤ (pool (descAt i)).card ∧ 2^b ≤ (2*r+3)^(l+1) ∧ 2^b ≤ (2*l+3)^r := by
  let q := project (Transit.start (descAt i))
  have ha : (hold _).Tests q b (Ladner.clock i (span b 0)) := by
    intro a c
    rw [hold_same]
    exact tests h hl hm a c
  exact ⟨_,_,direction_cost (descAt i) (some (eBit true)),
    cut_forward (high b) q ha ht,cut_reverse (high b) q ha ht⟩

/-! ## Two cuts and their disjoint charges -/

/-- The final delimiter of the first unit follows an encoded false bit. -/
lemma first_end (i : Name b) : ∃ y, Reader.first i = y ++ [eBit false, eBit false] := by
  have h (w : List Bool) :
      ∃ y, (delimit (delimit w)).map eBit = y ++ [eBit false, eBit false] := by
    simp only [delimit,List.flatMap_append,List.map_append]
    let a : List Bool → List Bool := fun z => z.flatMap fun b => [true,b]
    exact ⟨(a (a w)).map eBit ++ [eBit true],by simp only [List.append_assoc];rfl⟩
  simp only [Reader.first,Catalog.Split.head,Catalog.Split.middle,Catalog.Split.pad,
    List.replicate_zero,Catalog.Split.atom,encCNF,encList_cons,encList_nil,List.append_nil]
  exact h _

def low (b : ℕ) : Cut b (some (eBit false)) where
  left i := (first_end i).choose ++ [eBit false]
  right j := eBit false :: Reader.last j
  start i := by simp
  joins i j := by
    exact (Reader.split i j).trans ((congrArg (· ++ Reader.last j) (first_end i).choose_spec).trans
      ((show ∀ a b : List ℕ, a ++ [eBit false,eBit false] ++ b =
        a ++ [eBit false] ++ (eBit false :: b) from
        fun a b => by simp only [List.append_assoc,List.cons_append,List.nil_append]) _ _))
  ends i := by
    simp only [List.length_append,List.length_singleton,inputSymbol,Nat.add_one_ne_zero,
      ite_false,Nat.add_sub_cancel,List.drop_left,List.head?_cons]
  begins _ := rfl


def cheap (k : Key) := k.state = 0 ∧ k.work = []

def premium (k : Key) :=
  match k.input with
  | none => 0
  | some n => 6 + 4*n + if cheap k then 0 else 4

def rate (r : Entry) :=
  if Live r.2 then 5 + premium r.1 + moveFee r.2 else 0

lemma premium_size (w : Bits) : premium (keyDecoder.decode w) ≤ 2*w.length := by
  rw [premium]
  split
  · omega
  next n h =>
    change symDecoder.decode (undelimit (dropDelimited w)) = some n at h
    have h1 := sym_size h
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited w)
    have h3 := rest_cost w (by omega)
    split
    · omega
    next hn =>
      by_cases hz : (undelimit w).length = 0
      · have hw : dropDelimited (dropDelimited w) ≠ [] := by
          intro he
          apply hn
          refine ⟨hz,?_⟩
          change (frames (dropDelimited (dropDelimited w))).map symDecoder.decode = []
          rw [he,frames_nil,List.map_nil]
        have h4 := head_cost _ hw
        have h5 := List.length_pos_iff.mpr hw
        omega
      omega

lemma rate_size (w : Bits) : rate (row w) ≤ w.length := by
  change rate (keyDecoder.decode (undelimit w),actDecoder.decode (dropDelimited w)) ≤ _
  unfold rate
  split
  · next h =>
      have hk := premium_size (undelimit w)
      have ha := act_size (dropDelimited w) h
      have hw := rest_cost w (by omega)
      dsimp only
      omega
  omega

def bill (d : Desc) := ∑ r ∈ d.table.toFinset, rate r

lemma total_rate (w : Bits) :
    4 * bill (decodeDesc (undelimit w)) ≤ w.length := by
  let a := undelimit w
  let b := dropDelimited (dropDelimited a)
  have hr : (decodeDesc a).table = (frames b).map row := rfl
  have hc := Fourth.list_sum rate (decodeDesc a).table
  rw [hr,List.map_map] at hc
  have hh : ((frames b).map (rate ∘ row)).sum ≤ ((frames b).map List.length).sum :=
    List.sum_le_sum fun u _ => rate_size u
  have h1 := sizes b
  have h2 : b.length ≤ a.length :=
    (Turing.MultiTapeTM.length_dropDelimited_le _).trans (Turing.MultiTapeTM.length_dropDelimited_le _)
  have h3 : 2*a.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  change 4 * bill (decodeDesc a) ≤ _
  unfold bill
  rw [hr]
  apply le_trans (Nat.mul_le_mul_left 4 hc)
  omega


def bucket (d : Desc) (n : ℕ) :=
  d.table.toFinset.filter fun r => r.1.input = some n ∧ locate d r.1 = some r ∧ Live r.2

def lane (d : Desc) (n : ℕ) (v : SignType) :=
  (bucket d n).filter fun r => r.2.inputTape = v

def arrive (d : Desc) (r : Entry) :=
  Transit.pack d r.2.state (Transit.visible r.1.work r.2.workTapes)

lemma lane_count (d : Desc) (n : ℕ) (v : SignType) (hv : v ≠ .zero) :
    (targets d (some n) v).card ≤ (lane d n v).card := by
  have hm : Set.MapsTo (fun l : ↥(pool d) => some (some l))
      (↑(targets d (some n) v) : Set ↥(pool d)) ↑((lane d n v).image (arrive d)) := by
    intro l hl
    obtain ⟨k,hk,he⟩ := mem_image.mp (mem_filter.mp hl).2
    have hm := (mem_filter.mp hk).2
    cases hr : locate d ⟨k.val.1,some n,k.val.2⟩ with
    | none =>
      simp only [drive,hr] at hm
      exact (hv hm.symm).elim
    | some r =>
      obtain ⟨hu,hq⟩ := locate_spec hr
      simp only [drive,hr] at hm he
      have ha : Live r.2 := by
        left
        intro hn
        simp [Transit.pack,hn] at he
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hu,
        ?_,?_,ha⟩,hm⟩,?_⟩
      · rw [hq]
      · rwa [hq]
      rw [arrive,hq]
      exact he
  exact (card_le_card_of_injOn _ hm (fun _ _ _ _ h => Option.some.inj (Option.some.inj h))).trans
    card_image_le

lemma discount (d : Desc) (n : ℕ) : ((bucket d n).filter fun r => cheap r.1).card ≤ 1 := by
  refine card_le_one.mpr fun r hr s hs => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  obtain ⟨hs,h3,h4⟩ := mem_filter.mp hs
  obtain ⟨_,hi,hj,_⟩ := mem_filter.mp hr
  obtain ⟨_,hk,hl,_⟩ := mem_filter.mp hs
  have he : r.1 = s.1 := by
    have hu (k : Key) (ha : k.state = 0) (hb : k.work = []) (hc : k.input = some n) :
        k = ⟨0,some n,[]⟩ := by
      cases k
      simp only at ha hb hc
      rw [ha,hb,hc]
    exact (hu _ h1 h2 hi).trans (hu _ h3 h4 hk).symm
  rw [he,hl] at hj
  exact (Option.some.inj hj).symm


lemma both_lanes (d : Desc) (n : ℕ) :
    (targets d (some n) .neg).card + (targets d (some n) .pos).card ≤ (bucket d n).card := by
  have hh : Disjoint (lane d n .neg) (lane d n .pos) := by
    refine disjoint_left.mpr fun k hm hp => ?_
    have h := (mem_filter.mp hm).2.symm.trans (mem_filter.mp hp).2
    contradiction
  refine (Nat.add_le_add (lane_count d n .neg (by decide))
    (lane_count d n .pos (by decide))).trans ?_
  rw [← card_union_of_disjoint hh]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem bucket_cost (d : Desc) (n : ℕ) :
    (15+4*n)*(targets d (some n) .neg).card + (17+4*n)*(targets d (some n) .pos).card ≤
      (∑ r ∈ bucket d n, rate r) + 4 := by
  have h : (∑ r ∈ bucket d n, ((15+4*n) + moveFee r.2)) =
      ∑ r ∈ bucket d n, (rate r + if cheap r.1 then 4 else 0) := by
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨_,hi,_,hl⟩ := mem_filter.mp hr
    simp only [rate,ite_eq_left hl,premium,hi]
    split <;> omega
  simp only [moveFee,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h
  have h₁ := discount d n
  have h₂ := lane_count d n .pos (by decide)
  have h₃ := Nat.mul_le_mul_left (15+4*n) (both_lanes d n)
  change _ + (lane d n .pos).card * 2 = _ at h
  rw [←Nat.mul_add,mul_comm _ (15+4*n)] at h
  rw [Nat.mul_add] at h₃
  rw [show 17+4*n = (15+4*n)+2 by omega,Nat.add_mul (15+4*n) 2]
  omega

lemma separate (d : Desc) : Disjoint (bucket d 0) (bucket d 1) := by
  refine disjoint_left.mpr fun k hm hp => ?_
  have h := (mem_filter.mp hm).2.1.symm.trans (mem_filter.mp hp).2.1
  contradiction

lemma net_cost {i m : ℕ} (h : Matches sat m i) :
    (∑ r ∈ bucket (descAt i) 0, rate r) + (∑ r ∈ bucket (descAt i) 1, rate r) + 5 ≤
      bill (descAt i) := by
  obtain ⟨a,ha,_⟩ := starts ((matched h (by simp : ([] : List Bool).length ≤ m)).mpr nil_yes)
  have he : a.1.input = none := ha.2.1
  have hn : ∀ n, a ∉ bucket (descAt i) n := by
    intro n hn
    have hu := (mem_filter.mp hn).2.1
    rw [he] at hu
    contradiction
  have hw : 5 ≤ rate a := by
    rw [rate,ite_eq_left ha.2.2]
    omega
  have hs : insert a (bucket (descAt i) 0 ∪ bucket (descAt i) 1) ⊆
      (descAt i).table.toFinset := by
    exact insert_subset (List.mem_toFinset.mpr ha.1)
      (union_subset (filter_subset _ _) (filter_subset _ _))
  have ht := sum_le_sum_of_subset_of_nonneg (f:=rate) hs (by intros;omega)
  rw [sum_insert (by simp [hn]),sum_union (separate _)] at ht
  change _ ≤ bill (descAt i) at ht
  omega

def neg (d : Desc) (n : ℕ) := (targets d (some n) .neg).card
def pos (d : Desc) (n : ℕ) := (targets d (some n) .pos).card

theorem joint_cost {i m : ℕ} (h : Matches sat m i) :
    let d := descAt i
    4*(15*neg d 0 + 17*pos d 0 + 19*neg d 1 + 21*pos d 1) ≤ (Ladner.word i).length+12 := by
  have h0 := bucket_cost (descAt i) 0
  have h1 := bucket_cost (descAt i) 1
  have h2 := net_cost h
  have h3 : 4*bill (descAt i) ≤ (Ladner.word i).length := total_rate _
  dsimp only [neg,pos]
  omega


def feasible (b l r : ℕ) :=
  2^b ≤ (2*r+3)^(l+1) ∧ 2^b ≤ (2*l+3)^r

lemma limits {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0))
    {n : ℕ} (u : Cut b (some n)) :
    feasible b (neg (descAt i) n) (pos (descAt i) n) := by
  let q := project (Transit.start (descAt i))
  have ha : (hold _).Tests q b (Ladner.clock i (span b 0)) := by
    intro a c
    rw [hold_same]
    exact tests h hl hm a c
  exact ⟨cut_forward u q ha ht,cut_reverse u q ha ht⟩

theorem joint_limit {i b m : ℕ} (h : Matches sat m i) (hl : limited (descAt i))
    (hm : span b 0 ≤ m)
    (ht : (2*(pool (descAt i)).card+3) * (span b 0+2) ≤ Ladner.clock i (span b 0)) :
    ∃ l r L R : ℕ, feasible b l r ∧ feasible b L R ∧
      4*(15*l + 17*r + 19*L + 21*R) ≤ (Ladner.word i).length+12 := by
  refine ⟨_,_,_,_,limits h hl hm ht (n:=0) (low b),
    limits h hl hm ht (n:=1) (high b),joint_cost h⟩

lemma three (l r : ℕ) (h : feasible 3 l r) : 3 ≤ l+r ∧ 1 ≤ r := by
  unfold feasible at h
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun he => by
    subst r
    simp at h
  refine ⟨?_,hr⟩
  by_contra! hn
  have hl : l ≤ 1 := by omega
  have hr' : r ≤ 2 := by omega
  interval_cases l <;> interval_cases r <;> omega

set_option exponentiation.threshold 500 in
theorem fails_86 {i : ℕ} (hi : i+1 < 2^397) : ¬ Matches sat 86 i := by
  intro h
  have hh := restrict sat 86 h (by decide : 4 ≤ 86)
  have hs := Fourth.few_states hi
  rw [Transit.states] at hs
  have ht := (Nat.mul_le_mul_right (span 3 0+2)
    (show 2*(pool (descAt i)).card+3 ≤ 60 by omega)).trans
    (Fourth.saturation hh (by decide))
  obtain ⟨l,r,L,R,hf,hg,hw⟩ := joint_limit h (Fourth.divide hi hh) (by decide) ht
  have h₁ := three l r hf
  have h₂ := three L R hg
  have hp : (Ladner.word i).length ≤ 396 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  omega

end QGCT.Compact
