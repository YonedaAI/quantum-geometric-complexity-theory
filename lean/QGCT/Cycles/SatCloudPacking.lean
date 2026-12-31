module

public import QGCT.Cycles.SatCloudAdaptive

/-!
# Dense orthogonal rows in every large SAT slice

An address of b+1 bits allocates an independent unit-clause witness
bit at cost 8b+19. The same clause supplies 4b+9 disjoint switches
away from the positive vertex.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


variable {b t : ℕ}

def pins (b : ℕ) (u : BitString t) :=
  series fun i => atom (2^b+i.val) (u i)

def bodies (b : ℕ) (u : BitString t) :=
  List.ofFn fun i => delimit (delimit (encNat (2^b+i.val)) ++ [u i])

def packed (b p q : ℕ) (u : BitString t) :=
  encCNF (pins b u) ++ encCNF (filler p q)

def span (b t p q : ℕ) := t*(8*b+19) + gapLength p q

theorem pins_length (u : BitString t) (ht : t ≤ 2^b) :
    (encCNF (pins b u)).length = t*(8*b+19) := by
  refine series_length _ (fun i => ?_)
  have he : (encNat (2^b+i.val)).length = b+1 :=
    QGCT.Catalog.Split.number_length (d := b) ⟨i.val,i.isLt.trans_le ht⟩
  rw [atom_length,he]
  omega

theorem packed_length (u : BitString t) (ht : t ≤ 2^b) :
    (packed b p q u).length = span b t p q := by
  rw [packed,List.length_append,pins_length _ ht,filler_length,span]

theorem series_as_frames (f : Fin t → ℕ) (u : BitString t) :
    encCNF (series fun i => atom (f i) (u i)) =
    (List.ofFn fun i => delimit (delimit (encNat (f i)) ++ [u i])).flatMap delimit := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he (g : Fin (t+1) → CNF ℕ) :
        series g = g 0 ++ series (fun i => g i.succ) := by
      simp [series,List.ofFn_succ]
    rw [he,concat,ih (fun i => f i.succ) (fun i => u i.succ),
      List.ofFn_succ,List.flatMap_cons]
    simp only [atom,encCNF,Encoding.encList_singleton,Encoding.encProd_apply]
    rfl

theorem pins_frames (b : ℕ) (u : BitString t) :
    encCNF (pins b u) = (bodies b u).flatMap delimit :=
  series_as_frames (fun i => 2^b+i.val) u

theorem bodies_capacity (u : BitString t) (ht : t ≤ 2^b) :
    capacity (bodies b u) = t*(4*b+9) := by
  have hl := network_length (on 0) 0 (bodies b u) []
  rw [network_on,← pins_frames,List.append_nil,pins_length _ ht,
    show (bodies b u).length = t from List.length_ofFn,List.length_nil] at hl
  rw [show 8*b+19 = 2*(4*b+9)+1 by omega,mul_add,mul_one,mul_left_comm t 2] at hl
  omega

theorem packed_isolated (u : BitString t) (ht : t ≤ 2^b) (hk : k < t*(4*b+9)) :
    ∃ F : BitString (k+1) → Word, Isolated F (packed b p q u) := by
  rw [packed,pins_frames]
  exact ⟨_,network_isolated _ _ (by rwa [bodies_capacity _ ht])⟩

theorem packed_yes (u : BitString t) (hb : 1 ≤ b) :
    packed b p q u ∈ sat.language := by
  rw [sat_language]
  change cnfDecoder.decode (packed b p q u) ∈ SAT
  rw [packed,← concat,cnfDecoder.decode_enc,mem_SAT]
  let τ := fun j : ℕ => if h : 2^b ≤ j ∧ j-2^b < t then u ⟨j-2^b,h.2⟩ else true
  have hs (j : ℕ) (hj : j ≤ 1) : τ j = true := by
    have hh : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
    exact dite_eq_right (by omega)
  refine ⟨τ,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true_iff,pins,eval_series,
    filler,CNF.eval_append,Bool.and_eq_true_iff,eval_series]
  refine ⟨fun i => (eval_atom ..).mpr ?_,QGCT.Catalog.Split.eval_pad _ (hs 0 (by decide)) _,
    fun _ => (eval_atom ..).mpr (hs 1 le_rfl)⟩
  simp [τ]

theorem packed_decode (u : BitString t) :
    cnfDecoder.decode (packed b p q u) = pins b u ++ filler p q := by
  rw [packed,← concat,cnfDecoder.decode_enc]

theorem packed_disjoint {u v : BitString t} {w : BitString n}
    (hu : row n (packed b p q u) w = true) (hv : row n (packed b p q v) w = true) : u = v := by
  let A (z : BitString t) := SAT.assignment (cnfDecoder.decode (packed b p q z)) (List.ofFn w)
  have read (z : BitString t) (hz : row n (packed b p q z) w = true) (i : Fin t) :
      A z (2^b+i.val) = z i := by
    have he : CNF.eval (A z) (cnfDecoder.decode (packed b p q z)) = true := hz
    rw [packed_decode,CNF.eval_append,Bool.and_eq_true,pins,eval_series] at he
    exact (eval_atom ..).mp (he.1 i)
  have he : (pins b u).vars = (pins b v).vars := series_vars (fun _ => rfl)
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  ext i
  rw [← read u hu i,← read v hv i]
  simp only [A,SAT.assignment,packed_decode,ha,he]


end CloudGeometry

end QGCT.Cycles
