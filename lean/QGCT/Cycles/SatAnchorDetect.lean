module

public import QGCT.Cycles.SatAnchorMarks
public import QGCT.Cycles.SatHalf

/-!
# Exactly which raw input masks detect the embedded language

A distinguishing mask needs one position for every independent control.
Once all are present, the output changes have one sign in each marked
fiber. Hence no permutation can cancel even one changed row there.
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

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

def active (B : Description) (n : ℕ) :=
  ∃ x w : BitString n, event B (List.ofFn x) (List.ofFn w) = true

theorem as_pack {x w : List Bool} (h : event B x w = true) :
    pack (data x) (control x) = x := by
  obtain ⟨y,z,v,rfl,_⟩ := (event_iff ..).mp h
  rw [data_pack,control_pack]

theorem event_size {x w : BitString n}
    (h : event B (List.ofFn x) (List.ofFn w) = true) :
    (control (List.ofFn x)).length = count n := by
  simpa only [List.length_ofFn] using (event_count h).symm

theorem bit_at (x : BitString n) (p : Fin n) : (List.ofFn x)[p.val]? = some (x p) := by
  simp [p.isLt]

theorem exchange_bit (B : Description) (j : ℕ) (u : Pair n n) {p : Fin n}
    (h : ¬ reads (count n) p.val j) : u.1 p = (exchange B j u).1 p := by
  by_cases he : event B (List.ofFn u.1) (List.ofFn u.2) = true
  · apply Option.some.inj
    rw [← bit_at,← bit_at,exchange_word _ _ he]
    exact by_contra fun hn => h ⟨data (List.ofFn u.1),control (List.ofFn u.1),event_size he,
      by rw [as_pack he];exact hn⟩
  rw [exchange_idle _ _ he]

variable {S : Finset (Fin n)}

theorem missing (B : Description) (hs : ¬ covers n S) :
    ∃ π : Equiv.Perm (Pair n n), ∀ u, (π u).2 = u.2 ∧
      rows sat n u.1 u.2 = rows (compare B) n (π u).1 (π u).2 ∧
      Frame.fixes S u.1 (π u).1 := by
  unfold covers at hs
  push Not at hs
  obtain ⟨j,hj,hm⟩ := hs
  exact ⟨(involution B j).toPerm,fun u =>
    ⟨exchange_snd B j u,exchange_out _ hj _,fun p hp => exchange_bit B j u (hm p hp)⟩⟩

theorem frozen {x w y v : BitString n}
    (hx : event B (List.ofFn x) (List.ofFn w) = true)
    (hy : event B (List.ofFn y) (List.ofFn v) = true)
    (hc : covers n S) (he : Frame.fixes S x y) :
    rows sat n x w = rows sat n y v := by
  rw [rows,rows,event_check hx,event_check hy]
  apply congrArg parityBit
  apply List.ext_getElem ((event_size hx).trans (event_size hy).symm)
  intro i hi hj
  obtain ⟨p,hp,hr⟩ := hc i (hi.trans_eq (event_size hx))
  rw [← List.getD_eq_getElem _ false hi,← List.getD_eq_getElem _ false hj]
  apply read_bit hr (data (List.ofFn x)) (data (List.ofFn y)) _ _
    (event_size hx) (event_size hy)
  rw [as_pack hx,as_pack hy,bit_at,bit_at,he p hp]

theorem detects (ha : active B n) (hc : covers n S) :
    ¬ matching (rows sat n) (rows (compare B) n) S := by
  obtain ⟨x,w,hx⟩ := ha
  let b := rows sat n x w
  let U (D : Description) := univ.filter fun u : Pair n n =>
    Frame.fixes S x u.1 ∧ rows D n u.1 u.2 = b
  have hs : U (compare B) ⊂ U sat := by
    constructor
    · intro u hu
      obtain ⟨hm,hf,hr⟩ := mem_filter.mp hu
      have hn : event B (List.ofFn u.1) (List.ofFn u.2) ≠ true := by
        intro he
        have hh : sat.check (List.ofFn u.1,List.ofFn u.2) = b := (frozen hx he hc hf).symm
        rw [rows,compare_check,he,hh] at hr
        simp at hr
      rw [rows,compare_check,Bool.eq_false_iff.mpr hn,Bool.xor_false] at hr
      exact mem_filter.mpr ⟨hm,hf,hr⟩
    intro he
    have hm : (x,w) ∈ U sat := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl,rfl⟩
    have hh : rows (compare B) n x w = rows sat n x w := (mem_filter.mp (he hm)).2.2
    rw [rows,rows,compare_check,hx] at hh
    simp at hh
  intro h
  obtain ⟨π,hπ⟩ := (matching_iff ..).mp h
  have he : (U sat).card = (U (compare B)).card := by
    apply Finset.card_equiv π
    intro u
    have hf : Frame.fixes S x u.1 ↔ Frame.fixes S x (π u).1 :=
      forall_congr' fun j => forall_congr' fun hj => by rw [(hπ u).2 j hj]
    simp only [U,mem_filter,mem_univ,hf,(hπ u).1]
  exact (card_lt_card hs).ne he.symm

theorem inactive (hn : ¬ active B n) : rows sat n = rows (compare B) n := by
  funext x w
  have he : event B (List.ofFn x) (List.ofFn w) ≠ true := fun hh => hn ⟨x,w,hh⟩
  rw [rows,rows,compare_check,Bool.eq_false_iff.mpr he,Bool.xor_false]

theorem matching_criterion (B : Description) (S : Finset (Fin n)) :
    matching (rows sat n) (rows (compare B) n) S ↔ ¬(active B n ∧ covers n S) := by
  constructor
  · exact fun h he => detects he.1 he.2 h
  intro hn
  by_cases ha : active B n
  · obtain ⟨π,hπ⟩ := missing B (fun hc => hn ⟨ha,hc⟩)
    exact (matching_iff ..).mpr ⟨π,fun u => (hπ u).2⟩
  rw [inactive ha]
  exact ⟨1,fun _ _ _ => rfl⟩

theorem active_iff (hB : B.length = Polynomial.X) (n : ℕ) :
    active B n ↔ ∃ y : List Bool, n = width y.length ∧ y ∈ B.language := by
  constructor
  · rintro ⟨x,w,he⟩
    obtain ⟨y,z,v,hx,hz,hv,_,hb⟩ := (event_iff ..).mp he
    refine ⟨y,?_,?_⟩
    · rw [← List.length_ofFn (f := x),hx,shape _ _ hz]
    rw [Description.accepts,hB,Polynomial.eval_X]
    exact ⟨v,hv,hb⟩
  rintro ⟨y,rfl,hy⟩
  rw [Description.accepts,hB,Polynomial.eval_X] at hy
  obtain ⟨v,hv,he⟩ := hy
  refine ⟨bits (blank y) (blank_length y),bits (carry y.length v) (carry_length _ _ hv),?_⟩
  rw [bits_word,bits_word,event_iff]
  exact ⟨y,List.replicate y.length false,v,rfl,List.length_replicate,hv,rfl,he⟩

theorem active_at (hB : B.length = Polynomial.X) (k : ℕ) :
    active B (width k) ↔ ∃ y : List Bool, y.length = k ∧ y ∈ B.language := by
  rw [active_iff hB]
  exact exists_congr fun y => and_congr (by unfold width; omega) Iff.rfl

end Anchor

end PrefixGeometry

end QGCT.Cycles
