module

public import QGCT.Cycles.SatLimit

/-!
# Three fixed NP-complete descriptions at verifier distance one

There are two short, uniformly generated rejecting inputs at each positive
length. A comparison verifier allows one designated witness on one of
those inputs. The two comparisons and SAT have pairwise distinct slices.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

def pin (b : Bool) (n : ℕ) : List Bool :=
  if n ≤ 1 then [b] else false :: List.replicate (n-1) b

theorem pin_time (b : Bool) : ComputableInPolyTime (pin b) encUnary encBits := by
  have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const 1)
  have h2 := ComputableInPolyTime.unary_sub' (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const 1)
  have h3 := (ComputableInPolyTime.bitsReplicate b).comp h2
  have h4 := ComputableInPolyTime.bitsAppend (.const [false]) h3
  convert h1.ite' (.const [b]) h4 using 1
  funext n
  simp [pin]

theorem pin_length (b : Bool) (hn : 0 < n) : (pin b n).length = n := by
  unfold pin
  split <;> simp <;> omega

theorem pin_injective (hn : 0 < n) : Function.Injective (fun b => pin b n) := by
  intro a b h
  match n with
  | 0 => omega
  | 1 => simpa [pin] using h
  | k+2 => simp [pin,List.replicate_succ] at h; exact h.1

theorem pin_reject (b : Bool) (n : ℕ) : pin b n ∉ sat.language := by
  have h : [] ∈ frames (pin b n) := by
    unfold pin
    split
    · rw [unit_frame]; simp
    exact empty_frame _
  rw [Description.accepts]
  rintro ⟨w,_,hw⟩
  exact Bool.false_ne_true ((rejected h w).symm.trans hw)

def extraCheck (b : Bool) (p : List Bool × List Bool) :=
  if (p.1 == pin b p.1.length) && (p.1 == p.2) then true else sat.check p

theorem extra_time (b : Bool) :
    ComputableInPolyTime (extraCheck b) (encProd encBits encBits) encBool := by
  have hl := ComputableInPolyTime.fst encBits encBits
  have hr := ComputableInPolyTime.snd encBits encBits
  have hp := (pin_time b).comp (ComputableInPolyTime.length_bits.comp hl)
  exact (ComputableInPolyTime.bool_and.comp ((hl.beq hp).prod (hl.beq hr))).ite'
    (.const true) sat.efficient

def extra (b : Bool) : Description := ⟨Polynomial.X,extraCheck b,extra_time b⟩

def trio : Dictionary
  | none => sat
  | some b => extra b

theorem trio_length (a : Key) : (trio a).length = Polynomial.X := by cases a <;> rfl

theorem extra_iff (b : Bool) (x : List Bool) :
    x ∈ (extra b).language ↔ x = pin b x.length ∨ x ∈ sat.language := by
  rw [Description.accepts,Description.accepts, show (extra b).length = Polynomial.X from rfl,
    sat_length,Polynomial.eval_X]
  by_cases hx : x = pin b x.length
  · exact iff_of_true ⟨x,rfl,by
      change extraCheck b _ = true
      rw [extraCheck]
      apply ite_eq_left
      simp only [Bool.and_eq_true,beq_iff_eq]
      exact ⟨hx,trivial⟩⟩
      (Or.inl hx)
  rw [or_iff_right hx]
  apply exists_congr
  intro w
  change _ ∧ extraCheck b _ = true ↔ _
  simp [extraCheck,hx]

theorem pin_iff (a : Key) (b : Bool) (hn : 0 < n) :
    pin b n ∈ (trio a).language ↔ a = some b := by
  cases a with
  | none => simp [trio,pin_reject]
  | some c =>
    rw [trio,extra_iff,pin_length b hn,or_iff_left (pin_reject b n),Option.some.injEq,eq_comm]
    exact (pin_injective hn).eq_iff

theorem trio_separate : separate 0 trio := by
  intro a b hab n hn
  have aux : ∃ t : Bool, a = some t ↔ b ≠ some t := by
    revert hab
    clear hn n
    revert a b
    decide
  obtain ⟨t,ht⟩ := aux
  exact ⟨pin t n,pin_length _ hn,(pin_iff a t hn).trans (ht.trans (not_congr (pin_iff b t hn)).symm)⟩

theorem pad_pin (b : Bool) (x : List Bool) : padding ++ x ≠ pin b (padding ++ x).length := by
  have h : ¬(padding ++ x).length ≤ 1 := by
    rw [List.length_append]
    have : 2 ≤ padding.length := by decide
    omega
  rw [pin,ite_eq_right h]
  intro he
  exact Bool.false_ne_true (congrArg (fun w => w.headD false) he.symm)

theorem padded_trio (a : Key) (x : List Bool) :
    padding ++ x ∈ (trio a).language ↔ padding ++ x ∈ sat.language := by
  cases a with
  | none => rfl
  | some b => rw [trio,extra_iff,or_iff_right (pad_pin _ _)]

theorem trio_complete (a : Key) : NPComplete encBits (trio a).language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  refine ⟨Description.in_NP _,hc.2.trans ⟨fun x => padding ++ x, by fun_prop,fun x => ?_⟩⟩
  exact (padded_mem x).symm.trans (padded_trio a x).symm

theorem trio_PPoly (v : ℕ → Key) :
    mixture trio v ∈ PPolyOn encBits ↔ sat.language ∈ PPolyOn encBits := by
  refine ⟨?_,dictionary_PPoly trio v⟩
  have hr : PolyTimeReducible encBits encBits sat.language (mixture trio v) := by
    refine ⟨fun x => padding ++ x,by fun_prop,fun x => ?_⟩
    exact (padded_mem x).symm.trans (padded_trio (v (padding ++ x).length) x).symm
  exact hr.mem_PPolyOn

open QGCT.Langlands.Arithmetic

theorem extra_event {x w : BitString n} (b : Bool)
    (hd : rows sat n x w ≠ rows (extra b) n x w) :
    List.ofFn x = pin b n ∧ x = w := by
  change _ ≠ extraCheck b (List.ofFn x,List.ofFn w) at hd
  unfold extraCheck at hd
  split at hd
  · next h =>
      simp only [Bool.and_eq_true,beq_iff_eq,List.length_ofFn,List.ofFn_inj] at h
      exact h
  exact (hd rfl).elim

theorem trio_distance (a : Key) (n : ℕ) :
    tableDistance (whole sat n) (whole (trio a) n) ≤ 1 := by
  cases a with
  | none => simp [trio,tableDistance]
  | some b =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have h1 := extra_event (x := x ∘ Sum.inl) (w := x ∘ Sum.inr) b (mem_filter.mp hx).2
    have h2 := extra_event (x := y ∘ Sum.inl) (w := y ∘ Sum.inr) b (mem_filter.mp hy).2
    have he := List.ofFn_inj.mp (h1.1.trans h2.1.symm)
    funext i
    cases i with
    | inl i => exact congrFun he i
    | inr i => exact congrFun (h1.2.symm.trans (he.trans h2.2)) i

theorem maximum_rank {v : ℕ → Key} {D : Description} {d c : ℕ}
    (hv : Ramp trio 0 v) (hd : Segment trio 0 v d D) (hc : cutoff D d ≤ c)
    (K : Type*) [Field K] : (grid D c d K).rank = d+1 := by
  have hc' : cutoff D (0+d) ≤ c := by simpa
  have he := hv.rank_eq hd (trio_length none) K hc'
  have hh : cutoff (trio none) 0 = cutoff D 0 := by
    apply same_prefix_cutoff (trio_length none) hd.finite.1
    intro x w hx hw
    rw [hd.table x w (by omega) hw, hv.1 _ hx]
  have hb : cutoff (trio none) 0 ≤ c := hh.le.trans ((cutoff_mono D (Nat.zero_le d)).trans hc)
  have hm : seen (trio none) c 0 = {cutoff (trio none) 0} := by simp [seen,hb]
  rw [zero_add, grid_rank (trio none), hm, card_singleton] at he
  exact he.trans (Nat.add_comm _ _)

open FiniteField PowerSeries QGCT.Langlands

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- Even measuring every input-witness twist simultaneously through each
finite horizon with pairwise tolerance 2q permits a coherent sequence whose
finite-language realizations have full column rank and whose limit is
undecidable. -/
theorem maximal_endpoint :
    ∃ v, Ramp trio 0 v ∧ ¬IsDecidable (mixture trio v) encBits ∧
      (mixture trio v ∈ PPolyOn encBits ↔ sat.language ∈ PPolyOn encBits) ∧
      (∀ n, ∀ S : Finset (Fin n ⊕ Fin n),
        ‖coeff 1 (inputL h s (whole sat n) S) -
          coeff 1 (inputL h t (whole (trio (v n)) n) S)‖ ≤ 2 * (Nat.card k : ℝ)) ∧
      ∀ d, ∃ D : Description, Segment trio 0 v d D ∧ D.language ∈ P encBits ∧
        ∀ c, cutoff D d ≤ c → (grid D c d ℂ).rank = d+1 := by
  obtain ⟨v,hv,hn⟩ := undecidable_ramp trio_length trio_separate
  refine ⟨v,hv,hn,trio_PPoly v,?_,?_⟩
  · intro n
    exact (radius_iff h s t _ _).mpr (trio_distance _ n)
  intro d
  obtain ⟨D,hd⟩ := hv.2 d
  exact ⟨D,hd,hd.finite.2.mem_P,fun _ hc => maximum_rank hv hd hc ℂ⟩

end PrefixGeometry

end QGCT.Cycles
