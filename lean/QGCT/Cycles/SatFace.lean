module

public import QGCT.Cycles.SatSupport

/-!
# A large face of the original binary SAT verifier

A frame containing one bit decodes to a unit clause. A second frame has
that same literal first. Its remaining payload is immaterial to the truth
value. This uses the actual binary decoder, including truncated frames.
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

open Cslib.Logic.PL

def header (u : Bool) : List Bool := [true,u,false,true,false]

def face (x : List Bool) : Bool :=
  ((x.take 5 == header false) || (x.take 5 == header true)) &&
    (dropDelimited (x.drop 5) == [])

theorem face_computable : ComputableInPolyTime face encBits encBool := by
  unfold face
  have ht : ComputableInPolyTime (fun x => x.take 5) encBits encBits :=
    .bitsTakeWithInput .id' (.const 5)
  have hd := ComputableInPolyTime.dropDelimited.comp
    (ComputableInPolyTime.bitsDropWithInput .id' (.const 5))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_or.comp ((ht.beq (.const _)).prod (ht.beq (.const _)))).prod
      (hd.beq (.const _)))

theorem face_header (t : Bool) (v : List Bool) :
    face (header t ++ v) = true ↔ dropDelimited v = [] := by
  cases t <;> simp [face, header]

theorem face_iff (x : List Bool) :
    face x = true ↔ ∃ t v, x = header t ++ v ∧ dropDelimited v = [] := by
  constructor
  · intro h
    simp only [face, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨h|h,hv⟩
    · exact ⟨false,x.drop 5, h ▸ (List.take_append_drop 5 x).symm,hv⟩
    exact ⟨true,x.drop 5, h ▸ (List.take_append_drop 5 x).symm,hv⟩
  rintro ⟨t,v,rfl,hv⟩
  exact (face_header t v).mpr hv

theorem frames_face (t : Bool) (v : List Bool) (hv : dropDelimited v = []) :
    frames (header t ++ v) = [[t],false :: undelimit v] := by
  change frames (delimit [t] ++ true :: false :: v) = _
  rw [frames_delimit_append, frames_of_ne_nil (by simp)]
  simp [hv]

theorem unit_frame (t : Bool) : frames [t] = [[]] := by
  rw [frames_of_ne_nil (by simp)]
  cases t <;> simp

def literalDecoder := Decoder.pair Decoder.nat Decoder.bool

theorem first_clause (t : Bool) : (Decoder.list literalDecoder).decode [t] = [(0,false)] := by
  change (frames [t]).map _ = _
  rw [unit_frame]
  rfl

theorem second_clause (u : List Bool) :
    (Decoder.list literalDecoder).decode (false :: u) =
      (0,false) :: (Decoder.list literalDecoder).decode u := by
  change (frames (false :: u)).map _ = _
  rw [frames_of_ne_nil (by simp)]
  rfl

theorem decoded_face {x : List Bool} (hx : face x = true) :
    ∃ c : Clause ℕ, cnfDecoder.decode x = [[(0,false)], (0,false) :: c] := by
  obtain ⟨t,v,rfl,hv⟩ := (face_iff x).mp hx
  refine ⟨(Decoder.list literalDecoder).decode (undelimit v), ?_⟩
  change (frames _).map (Decoder.list literalDecoder).decode = _
  rw [frames_face t v hv, List.map_cons, List.map_cons, List.map_nil, first_clause, second_clause]

theorem face_check {x : List Bool} (hx : face x = true) (u : Bool) (w : List Bool) :
    sat.check (x,u :: w) = !u := by
  obtain ⟨c,hc⟩ := decoded_face hx
  rw [sat_check, hc, SAT.verifier]
  let φ : CNF ℕ := [[(0,false)], (0,false) :: c]
  have he : SAT.assignment φ (u :: w) 0 = u := rfl
  change φ.eval (SAT.assignment φ (u :: w)) = _
  change CNF.eval (SAT.assignment φ (u :: w)) [[(0,false)], (0,false) :: c] = _
  simp only [CNF.eval_cons, Clause.eval_cons, CNF.eval_nil, Clause.eval_nil, Literal.eval, he]
  cases u <;> simp

theorem tail_substitute (a b : List Bool) (s t : Bool)
    (h : Odd a.length ∨ b = []) :
    dropDelimited (a ++ s :: b) = [] ↔ dropDelimited (a ++ t :: b) = [] := by
  match a with
  | [] =>
    have hb : b = [] := h.resolve_left (by simp)
    subst b
    cases s <;> cases t <;> simp
  | [true] => exact Iff.rfl
  | false :: l => simp
  | true :: _ :: l =>
    have hl : Odd l.length ∨ b = [] := by
      rcases h with ⟨k,hk⟩|hb
      · exact .inl ⟨k-1, by simp only [List.length_cons] at hk; omega⟩
      exact .inr hb
    exact tail_substitute l b s t hl

theorem face_substitute (a b : List Bool) (s t : Bool)
    (h : a.length = 1 ∨ (5 ≤ a.length ∧ (Even a.length ∨ b = []))) :
    face (a ++ s :: b) = face (a ++ t :: b) := by
  rcases h with ha|⟨ha,hb⟩
  · obtain ⟨v, rfl⟩ : ∃ v, a = [v] := by
      cases a with
      | nil => simp at ha
      | cons v l => exact ⟨v, by simpa using ha⟩
    cases v <;> cases s <;> cases t <;> simp [face,header]
  have h : Odd (a.drop 5).length ∨ b = [] := by
    rcases hb with ⟨k,hk⟩|hb
    · exact .inl ⟨k-3, by rw [List.length_drop]; omega⟩
    exact .inr hb
  apply Bool.eq_iff_iff.mpr
  simp only [face,List.take_append_of_le_length ha,List.drop_append_of_le_length ha,
    Bool.and_eq_true, beq_iff_eq, tail_substitute (a.drop 5) b s t h]

theorem split_toggle (x : BitString n) (j : Fin n) :
    ∃ a b : List Bool, a.length = j.val ∧ a.length + b.length + 1 = n ∧
      List.ofFn x = a ++ x j :: b ∧
      List.ofFn (toggle j x) = a ++ (!(x j)) :: b := by
  let a := (List.ofFn x).take j.val
  let b := (List.ofFn x).drop (j.val+1)
  have ha : a.length = j.val := by simp [a]
  have hb : b.length = n - (j.val+1) := by simp [b]
  have he (y : BitString n) :
      List.ofFn y = (List.ofFn y).take j.val ++ y j :: (List.ofFn y).drop (j.val+1) := by
    have hj : j.val < (List.ofFn y).length := by simp
    conv_lhs => rw [← List.take_append_drop j.val (List.ofFn y)]
    rw [List.drop_eq_getElem_cons hj, List.getElem_ofFn]
  refine ⟨a,b,ha,by omega,he x,?_⟩
  have h1 : (List.ofFn (toggle j x)).take j.val = a := by
    apply List.ext_getElem
    · simp [a]
    intro i hi hi'
    have hij : i < j.val := by rw [ha] at hi'; exact hi'
    rw [List.getElem_take, List.getElem_ofFn]
    change _ = ((List.ofFn x).take j.val)[i]
    rw [List.getElem_take, List.getElem_ofFn]
    exact ite_eq_right (fun he => (Nat.ne_of_lt hij) (congrArg Fin.val he))
  have h2 : (List.ofFn (toggle j x)).drop (j.val+1) = b := by
    apply List.ext_getElem
    · simp [b]
    intro i hi hi'
    rw [List.getElem_drop, List.getElem_ofFn]
    change _ = ((List.ofFn x).drop (j.val+1))[i]
    rw [List.getElem_drop, List.getElem_ofFn]
    exact ite_eq_right (fun he => (show j.val + 1 + i ≠ j.val by omega) (congrArg Fin.val he))
  rw [he (toggle j x), h1, h2]
  simp [toggle]

def freePosition (j : Fin n) : Prop :=
  j.val = 1 ∨ (5 ≤ j.val ∧ (Even j.val ∨ j.val + 1 = n))

theorem face_toggle (x : BitString n) {j : Fin n} (hj : freePosition j) :
    face (List.ofFn (toggle j x)) = face (List.ofFn x) := by
  obtain ⟨a,b,ha,hb,hx,ht⟩ := split_toggle x j
  rw [ht,hx]
  apply face_substitute
  rw [ha]
  exact hj.imp_right fun h =>
    ⟨h.1, h.2.imp_right fun he => List.length_eq_zero_iff.mp (by omega)⟩

def freeCoord (i : Fin (n/2-1)) : Fin n :=
  ⟨if i.val = 0 then 1 else min (2*i.val+4) (n-1), by split <;> omega⟩

theorem freeCoord_free (i : Fin (n/2-1)) :
    freePosition (freeCoord (n := n) i) := by
  simp only [freePosition, freeCoord]
  split
  · exact Or.inl rfl
  right
  refine ⟨by omega,?_⟩
  rcases le_total (2*i.val+4) (n-1) with h|h
  · exact .inl ⟨i.val+2, by omega⟩
  exact .inr (by omega)

theorem freeCoord_injective (n : ℕ) : Function.Injective (freeCoord (n := n)) := by
  intro i j hij
  have := congrArg Fin.val hij
  simp only [freeCoord] at this
  split_ifs at this <;> omega

theorem missing_free {S : Finset (Fin n)} (hs : S.card < n/2-1) :
    ∃ j, j ∉ S ∧ freePosition j := by
  by_contra! h
  have hi : univ.image (freeCoord (n := n)) ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact by_contra fun hn => h _ hn (freeCoord_free i)
  have hc := Finset.card_le_card hi
  rw [card_image_of_injective _ (freeCoord_injective n), card_univ, Fintype.card_fin] at hc
  exact hs.not_ge hc

theorem padding_closed (n : ℕ) : dropDelimited (List.replicate n true) = [] := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k+2 => exact padding_closed k

def inside (x : BitString n) : Prop := face (List.ofFn x) = true

theorem inside_nonempty (hn : 5 ≤ n) : ∃ x : BitString n, inside x := by
  let l := header false ++ List.replicate (n-5) true
  have hl : l.length = n := by simp [l,header]; omega
  have hi : inside l.get := by
    unfold inside
    rw [List.ofFn_get]
    exact (face_header _ _).mpr (padding_closed _)
  exact hl ▸ (show ∃ x : BitString l.length, inside x from ⟨_,hi⟩)

theorem free_prescribed (hn : 5 ≤ n) (b : BitString (n/2-1)) :
    ∃ x : BitString n, inside x ∧ ∀ i, x (freeCoord i) = b i := by
  have aux (S : Finset (Fin (n/2-1))) :
      ∃ x : BitString n, inside x ∧ ∀ i ∈ S, x (freeCoord i) = b i := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := inside_nonempty hn
      exact ⟨x,hx,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨x,hx,hb⟩ := ih
      by_cases he : x (freeCoord j) = b j
      · exact ⟨x,hx,(forall_mem_insert _ _ _).mpr ⟨he,hb⟩⟩
      refine ⟨toggle (freeCoord j) x, ?_, (forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
      · exact (face_toggle x (freeCoord_free j)).trans hx
      · simp only [toggle, ite_true]
        cases a : x (freeCoord j) <;> cases c : b j <;> simp_all
      intro i hi
      have hn : freeCoord (n := n) i ≠ freeCoord j :=
        fun hij => hj ((freeCoord_injective n hij) ▸ hi)
      simp [toggle, hn, hb i hi]
  simpa only [mem_univ, forall_const] using aux univ

theorem card_inside (hn : 5 ≤ n) :
    2^(n/2-1) ≤ (univ.filter fun x : BitString n => inside x).card := by
  let f : {x : BitString n // inside x} → BitString (n/2-1) := fun x i => x.val (freeCoord i)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨x,hx,hb⟩ := free_prescribed hn b
    exact ⟨⟨x,hx⟩,funext hb⟩
  have h := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_subtype] at h
  simpa [BitString] using h

end PrefixGeometry

end QGCT.Cycles
