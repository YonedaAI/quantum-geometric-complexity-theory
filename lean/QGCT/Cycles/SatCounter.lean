module

public import QGCT.Cycles.SatFace
public import QGCT.Cycles.SatArithmetic

/-!
# A linear lower bound for input-only arithmetic recovery at the actual SAT table

A single uniform comparison verifier replaces a redundant unit-clause face
by parity. On every input mask missing a free position, exchange the
unobserved parity with the first witness bit. This preserves every other
witness label as well.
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

def rival : Description where
  length := Polynomial.X
  check p := if face p.1 then parityBit p.1 else sat.check p
  efficient := (face_computable.comp (ComputableInPolyTime.fst _ _)).ite'
    (parity_computable.comp (ComputableInPolyTime.fst _ _)) sat.efficient

theorem rival_length : rival.length = Polynomial.X := rfl

theorem actual_on_face {x : BitString (n+1)} (hx : inside x) (w : BitString (n+1)) :
    rows sat (n+1) x w = !(w 0) := by
  unfold rows
  rw [List.ofFn_succ (f := w)]
  exact face_check hx _ _

theorem rival_on_face {x : BitString n} (hx : inside x) (w : BitString n) :
    rows rival n x w = parityBit (List.ofFn x) := ite_eq_left hx

theorem rival_off_face {x : BitString n} (hx : ¬inside x) (w : BitString n) :
    rows rival n x w = rows sat n x w := ite_eq_right hx

def interchange (j : Fin (n+1)) (u : Pair (n+1) (n+1)) : Pair (n+1) (n+1) :=
  if inside u.1 ∧ parityBit (List.ofFn u.1) = u.2 0 then
    (toggle j u.1, toggle 0 u.2)
  else u

theorem interchange_involutive {j : Fin (n+1)} (hj : freePosition j) :
    Function.Involutive (interchange j) := by
  rintro ⟨x,w⟩
  by_cases h : inside x ∧ parityBit (List.ofFn x) = w 0
  · have ht : inside (toggle j x) := (face_toggle x hj).trans h.1
    have he : parityBit (List.ofFn (toggle j x)) = toggle 0 w 0 := by
      rw [toggle_parity, h.2]
      simp [toggle]
    simp only [interchange, h, ht, he, and_self, ite_true, toggle_twice]
  simp only [interchange, h, ite_false]

theorem interchange_value (j : Fin (n+1)) (hj : freePosition j) (u : Pair (n+1) (n+1)) :
    rows sat (n+1) u.1 u.2 =
      rows rival (n+1) (interchange j u).1 (interchange j u).2 := by
  unfold interchange
  split
  · next h =>
      have ht : inside (toggle j u.1) := (face_toggle u.1 hj).trans h.1
      exact (actual_on_face h.1 _).trans ((congrArg Bool.not h.2.symm).trans
        ((toggle_parity _ _).symm.trans (rival_on_face ht _).symm))
  next h =>
    by_cases hx : inside u.1
    · have he : parityBit (List.ofFn u.1) ≠ u.2 0 := fun he => h ⟨hx,he⟩
      rw [actual_on_face hx, rival_on_face hx]
      cases a : parityBit (List.ofFn u.1) <;> cases b : u.2 0 <;> simp_all
    exact (rival_off_face hx u.2).symm

theorem interchange_input (j : Fin (n+1)) (u : Pair (n+1) (n+1))
    {i : Fin (n+1)} (hi : i ≠ j) : u.1 i = (interchange j u).1 i := by
  unfold interchange
  split <;> simp [toggle,hi]

theorem interchange_witness (j : Fin (n+1)) (u : Pair (n+1) (n+1))
    {i : Fin (n+1)} (hi : i ≠ 0) : u.2 i = (interchange j u).2 i := by
  unfold interchange
  split <;> simp [toggle,hi]

theorem rival_matching {S : Finset (Fin n)} (hs : S.card < n/2-1) :
    matching (rows sat n) (rows rival n) S := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨j,hj,hf⟩ := missing_free hs
    rw [matching_iff]
    exact ⟨(interchange_involutive hf).toPerm,
      fun u => ⟨interchange_value j hf u,fun i hi => interchange_input j u
        (by rintro rfl; exact hj hi)⟩⟩

theorem rival_fine {T : Finset (Coordinates (n+1) (n+1))} {j : Fin (n+1)}
    (hj : freePosition j) (hi : inputMark j ∉ T) (hw : some (.inr 0) ∉ T) :
    agrees (rows sat (n+1)) (rows rival (n+1)) T := by
  refine ⟨(interchange_involutive hj).toPerm, ?_⟩
  rintro u (_|i|i) ha
  · exact interchange_value j hj u
  · exact interchange_input j u (by rintro rfl; exact hi ha)
  exact interchange_witness j u (by rintro rfl; exact hw ha)

def altered (x : BitString n) : Prop :=
  List.ofFn x ∈ sat.language ∧ List.ofFn x ∉ rival.language

theorem altered_iff (x : BitString (n+1)) :
    altered x ↔ inside x ∧ parityBit (List.ofFn x) = false := by
  unfold altered
  rw [short_accepts sat_length, short_accepts rival_length]
  by_cases hx : inside x
  · have ha : ∃ w, rows sat (n+1) x w = true :=
      ⟨fun _ => false,actual_on_face hx _⟩
    simp only [ha, hx, rival_on_face hx, true_and, exists_const, Bool.not_eq_true]
  simp [hx, rival_off_face hx]

theorem card_altered (hn : 5 ≤ n) :
    2 * (univ.filter (fun x : BitString n => altered x)).card =
      (univ.filter (fun x : BitString n => inside x)).card := by
  cases n with
  | zero => omega
  | succ n =>
    let j : Fin (n+1) := ⟨1,by omega⟩
    have hj : freePosition j := Or.inl rfl
    let U := univ.filter (fun x : BitString (n+1) => inside x)
    let P := fun x : BitString (n+1) => parityBit (List.ofFn x) = false
    have he : (univ.filter (fun x : BitString (n+1) => altered x)) = U.filter P := by
      ext x
      simp [U,P,altered_iff]
    have hd : (U.filter P).card = (U.filter (fun x => ¬P x)).card := by
      apply Finset.card_equiv (show Function.Involutive (toggle j) from toggle_twice j).toPerm
      intro x
      change _ ↔ toggle j x ∈ _
      simp only [mem_filter, U, P]
      unfold inside
      rw [face_toggle x hj, toggle_parity]
      simp
    rw [he,two_mul]
    exact (congrArg ((U.filter P).card + ·) hd).trans (card_filter_add_card_filter_not P)

theorem many_altered (hn : 5 ≤ n) :
    2^(n/2-2) ≤ (univ.filter (fun x : BitString n => altered x)).card := by
  have h := card_inside hn
  rw [← card_altered hn, show n/2-1 = (n/2-2)+1 by omega, pow_succ] at h
  omega

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem rival_frobenius {S : Finset (Fin n)} (hs : S.card < n/2-1) :
    SimultaneousFrob h s (readout (rows sat n)) (readout (rows rival n)) (insertNone S) :=
  (simultaneous_iff h s _ _ _).mpr (rival_matching hs)

theorem rival_probes {S : Finset (Fin n)} (hs : S.card < n/2-1)
    {T : Finset (Option (Fin n))} (ht : T ⊆ insertNone S) :
    wireL h s (readout (rows sat n)) T = wireL h t (readout (rows rival n)) T :=
  (matching_L_iff h s t _ _ S).mp (rival_matching hs) T ht

theorem rival_full_fails (hn : 5 ≤ n) :
    ¬ SimultaneousFrob h s (readout (rows sat n)) (readout (rows rival n)) univ := by
  have he : insertNone (univ : Finset (Fin n)) = univ := by ext (_|i) <;> simp
  rw [← he, simultaneous_iff]
  intro hm
  have hh := many_altered hn
  have hpos : 0 < 2^(n/2-2) := by positivity
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hpos.trans_le hh)
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  have he := same_answers hm x
  rw [← short_accepts sat_length, ← short_accepts rival_length] at he
  exact hb (he.mp ha)

open Cslib.Logic.PL

def tautology : Clause ℕ := [(0,true), (0,false)]

def padding : List Bool := delimit (encList (encProd encNat encBool) tautology)

theorem pad_off (x : List Bool) : face (padding ++ x) = false := by
  have hp : (padding ++ x).take 5 = [true,true,true,false,true] := rfl
  rw [face,hp]
  rfl

theorem pad_decode (x : List Bool) :
    cnfDecoder.decode (padding ++ x) = tautology :: cnfDecoder.decode x := by
  change (frames (padding ++ x)).map (Decoder.list literalDecoder).decode = _
  rw [padding, frames_delimit_append, List.map_cons,
    (Decoder.list literalDecoder).decode_enc tautology]
  rfl

theorem padded_mem (x : List Bool) : padding ++ x ∈ sat.language ↔ x ∈ sat.language := by
  rw [sat_language]
  change cnfDecoder.decode (padding ++ x) ∈ SAT ↔ cnfDecoder.decode x ∈ SAT
  rw [pad_decode]
  change (∃ σ, CNF.eval σ (tautology :: cnfDecoder.decode x) = true) ↔
    ∃ σ, CNF.eval σ (cnfDecoder.decode x) = true
  apply exists_congr
  intro σ
  cases h : σ 0 <;> simp [tautology,h]

theorem padded_rival (x : List Bool) :
    padding ++ x ∈ rival.language ↔ padding ++ x ∈ sat.language := by
  rw [Description.accepts, Description.accepts, rival_length, sat_length]
  apply exists_congr
  intro w
  exact and_congr Iff.rfl (iff_of_eq (congrArg (· = true)
    (show rival.check (padding ++ x,w) = sat.check (padding ++ x,w) from
      ite_eq_right (t := parityBit (padding ++ x)) (Bool.eq_false_iff.mp (pad_off x)))))

theorem rival_reduction :
    PolyTimeReducible encBits encBits sat.language rival.language := by
  refine ⟨fun x => padding ++ x, by fun_prop, fun x => ?_⟩
  exact (padded_mem x).symm.trans (padded_rival x).symm

theorem rival_complete : NPComplete encBits rival.language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  exact ⟨Description.in_NP _, hc.2.trans rival_reduction⟩

open Filter

theorem rival_rank (K : Type*) [Field K] :
    Tendsto (fun i => (grid rival i i K).rank) atTop atTop ↔
      Tendsto (fun i => (grid sat i i K).rank) atTop atTop := by
  rw [rank_limit, rank_limit, sat_language]
  exact not_congr (rival_complete.mem_P_iff_mem_P complete)

end PrefixGeometry

end QGCT.Cycles
