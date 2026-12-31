module

public import QGCT.Quantum.SatFlowAddress

/-!
# Two lists of records as unit clauses with one occurrence per input bit
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

abbrev Stencil (I : Type) := List (Bool ⊕ I)

def render (x : I → Bool) (w : Stencil I) : List Bool := w.map (Sum.elim id x)

def framed (w : Stencil I) : Stencil I :=
  w.flatMap (fun c => [.inl true,c]) ++ [.inl false]

@[simp] lemma render_frame (x : I → Bool) (w : Stencil I) :
    render x (framed w) = delimit (render x w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change true :: Sum.elim id x c :: render x (framed w) = _
    rw [ih]
    rfl

@[simp] lemma render_append (x : I → Bool) (v w : Stencil I) :
    render x (v ++ w) = render x v ++ render x w := List.map_append ..

def fixed (l : List Bool) : Stencil I := l.map Sum.inl

@[simp] lemma render_fixed (x : I → Bool) (l : List Bool) :
    render x (fixed l) = l := by
  simp only [render,fixed,List.map_map,show Sum.elim id x ∘ Sum.inl = id from rfl,List.map_id]

section Positions
variable [DecidableEq I] [BEq I] [LawfulBEq I]

lemma count_fn (f : Fin n → Bool ⊕ I) (v : Bool ⊕ I) :
    (List.ofFn f).count v = ∑ i, if f i = v then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    simp [add_comm]

@[simp] lemma count_frame (i : I) (w : Stencil I) :
    (framed w).count (.inr i) = w.count (.inr i) := by
  induction w with
  | nil => simp [framed]
  | cons c w ih =>
    change (List.cons (.inl true) (c :: framed w)).count (.inr i) = _
    simp [List.count_cons,ih]

omit [DecidableEq I] in
@[simp] lemma count_fixed (i : I) (l : List Bool) :
    (fixed l).count (.inr i) = 0 := by
  exact List.count_eq_zero.mpr (by simp [fixed])

/-- Every data position occurs exactly once, so the whole layout
is a fixing of exterior bits, with no duplications. -/
theorem positions (w : Stencil I) (hl : w.length = L)
    (hw : ∀ i, w.count (.inr i) = 1) :
    ∃ e : I ↪ Fin L, ∃ pad : BitString L,
      ∀ x, List.ofFn (extend e x pad) = render x w := by
  subst L
  have hg (i : I) : ∃ j : Fin w.length, ∀ k, w.get k = .inr i ↔ k = j := by
    have hh := count_fn w.get (.inr i)
    rw [List.ofFn_get,hw,sum_boole,Nat.cast_id] at hh
    obtain ⟨j,hj⟩ := card_eq_one.mp hh.symm
    exact ⟨j,fun k => by simpa using Finset.ext_iff.mp hj k⟩
  choose e he using hg
  let p : I ↪ Fin w.length := ⟨e,fun i j h => Sum.inr.inj
    (((he i (e i)).mpr rfl).symm.trans ((he j (e i)).mpr h))⟩
  let pad := fun a => Sum.elim id (fun _ => false) (w.get a)
  refine ⟨p,pad,fun x => ?_⟩
  conv_rhs => rw [render,← List.ofFn_get w,List.map_ofFn]
  apply congrArg List.ofFn
  funext a
  rw [Function.comp_apply]
  cases ha : w.get a with
  | inl v =>
    rw [extend_apply']
    · unfold pad
      rw [ha]
      rfl
    rintro ⟨i,hi⟩
    have := (he i a).mpr hi.symm
    rw [ha] at this
    contradiction
  | inr i =>
    have h : a = p i := (he i a).mp ha
    rw [h,p.injective.extend_apply]
    rfl

end Positions

open SatFlow (address address_inj address_size address_lower tag_bits)

abbrev Raw (n b : ℕ) := Bool × Fin n × Fin b

def item (x : Raw n b → Bool) (s : Bool) (i : Fin n) : BitString b :=
  fun j => x (s,i,j)

/-- All records in one list must differ from all records in the other.
Repetitions inside either list are unrestricted. -/
def Apart (x : Raw n b → Bool) := ∀ i j, item x true i ≠ item x false j

def units (x : Raw n b → Bool) (s : Bool) : CNF ℕ :=
  List.ofFn fun i => [(address (item x s i),s)]

def formula (x : Raw n b → Bool) : CNF ℕ := units x true ++ units x false

lemma eval_units (x : Raw n b → Bool) (s : Bool) (τ : ℕ → Bool) :
    (units x s).eval τ = true ↔ ∀ i, τ (address (item x s i)) = s := by
  simp only [units,CNF.eval_eq_true_iff,List.mem_ofFn,forall_exists_index]
  simp

lemma eval_formula (x : Raw n b → Bool) (τ : ℕ → Bool) :
    (formula x).eval τ = true ↔
      (∀ i, τ (address (item x true i)) = true) ∧ ∀ i, τ (address (item x false i)) = false := by
  rw [formula,CNF.eval_append,Bool.and_eq_true_iff,eval_units,eval_units]

theorem formula_iff (x : Raw n b → Bool) : formula x ∈ SAT ↔ Apart x := by
  rw [mem_SAT,CNF.Satisfiable]
  constructor
  · rintro ⟨τ,h⟩ i j he
    obtain ⟨hp,hn⟩ := (eval_formula x τ).mp h
    have h₁ := hp i
    simp [he,hn] at h₁
  intro h
  let τ := fun a => decide (∃ i, address (item x true i) = a)
  refine ⟨τ,(eval_formula x τ).mpr ⟨fun i => ?_,fun j => ?_⟩⟩
  · exact decide_eq_true ⟨i,rfl⟩
  exact decide_eq_false fun ⟨i,hi⟩ => h i j (address_inj hi)

/-- The (fixed) high tag 8 keeps names disjoint from padding names.
Only the low b digits are input bits. -/
def unitWord (b : ℕ) (s : Bool) (i : Fin n) : Stencil (Raw n b) :=
  framed (framed (framed (List.ofFn (fun k => .inr (s,i,k)) ++ fixed (8:ℕ).bits)
    ++ fixed [s]))

lemma render_unit (x : Raw n b → Bool) (s : Bool) (i : Fin n) :
    render x (unitWord b s i) = encCNF [[(address (item x s i),s)]] := by
  simp only [unitWord,render_frame,render_append,render_fixed,encCNF,encList_cons,encList_nil,
    List.append_nil]
  have hh : render x (List.ofFn fun k : Fin b => .inr (s,i,k)) ++ (8:ℕ).bits =
      encNat (address (item x s i)) := by
    rw [Encoding.encNat_apply,SatFlow.address,tag_bits,render,List.map_ofFn]
    rfl
  rw [hh]
  rfl

def half (n b : ℕ) (s : Bool) : Stencil (Raw n b) :=
  (List.ofFn (unitWord b s)).flatten

lemma render_half (x : Raw n b → Bool) (s : Bool) :
    render x (half n b s) = encCNF (units x s) := by
  have hh (l : List (Fin n)) :
      render x (l.flatMap (unitWord b s)) =
        encCNF (l.map fun i => [(address (item x s i),s)]) := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,render_append,render_unit,ih,List.map_cons]
      simp only [encCNF,encList_cons,encList_nil,List.append_nil]
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,half,units] using
    hh (List.ofFn id)

lemma count_unit (s t : Bool) (i j : Fin n) (k : Fin b) :
    (unitWord b s i).count (.inr (t,j,k)) = if s = t ∧ i = j then 1 else 0 := by
  simp only [unitWord,count_frame,List.count_append,count_fixed,Nat.add_zero,count_fn,
    Sum.inr.injEq,Prod.mk.injEq]
  by_cases hs : s = t <;> by_cases hi : i = j <;> simp [hs,hi]

lemma count_half (s t : Bool) (j : Fin n) (k : Fin b) :
    (half n b s).count (.inr (t,j,k)) = if s = t then 1 else 0 := by
  rw [half,List.count_flatten,List.map_ofFn,List.sum_ofFn]
  by_cases hs : s = t <;> simp [count_unit,hs]

lemma unit_length (b : ℕ) (s : Bool) (i : Fin n) : (unitWord b s i).length = 8*b+43 := by
  have he := congrArg List.length (render_unit (b:=b) (fun _ => false) s i)
  simp [render,encCNF,Encoding.encNat_apply,Nat.size_eq_bits_len,address_size] at he
  omega

lemma half_length (n b : ℕ) (s : Bool) : (half n b s).length = n*(8*b+43) := by
  rw [half,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp [unit_length]

def layout (n b : ℕ) := half n b true ++ half n b false

def width (n b : ℕ) := n * (16*b+86)

lemma render_layout (x : Raw n b → Bool) : render x (layout n b) = encCNF (formula x) := by
  rw [layout,render_append,render_half,render_half,formula]
  exact (encList_append _ _ _).symm

lemma count_layout (i : Raw n b) : (layout n b).count (.inr i) = 1 := by
  rcases i with ⟨s,j,k⟩
  cases s <;> simp [layout,count_half]

lemma layout_length (n b : ℕ) : (layout n b).length = width n b := by
  rw [layout,List.length_append,half_length,half_length,width]
  ring

end QGCT.Quantum.SatRoute
