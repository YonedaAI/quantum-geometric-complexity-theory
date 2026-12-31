module

public import QGCT.Cycles.SatCloudTiles

/-!
# Simultaneous orthogonal witness rows and isolated vertices

The prefix includes two pins for the tile argument and r independent
pins for witness separation. The verifier is evaluated on actual raw
words, including its decoding of incomplete inner frames.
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


open QGCT.Deletion (formula parse clause lit semantics)
variable {b t : ℕ}

def header (b p q : ℕ) (u : BitString r) := packed b (p+1) (q+1) u

def needle (b p q t : ℕ) (u : BitString r) :=
  header b p q u ++ tiles (on (8*t)) 0 t

def extent (b r p q t : ℕ) := span b r (p+1) (q+1) + 9*t

theorem header_prefix (b p q : ℕ) (u : BitString r) (x : Word) :
    formula (header b p q u ++ x) =
      (pins b u ++ filler (p+1) (q+1)) ++ formula x := by
  rw [header,packed,← concat,read_prefix]

theorem header_fixes (p q : ℕ) (τ : ℕ → Bool)
    (h : CNF.eval τ (filler (p+1) (q+1)) = true) :
    τ 0 = true ∧ τ 1 = true := by
  rw [filler,CNF.eval_append,Bool.and_eq_true,eval_series] at h
  refine ⟨?_,(eval_atom ..).mp (h.2 0)⟩
  have h₀ := h.1
  rw [QGCT.Catalog.Split.pad,List.replicate_succ] at h₀
  simpa [Clause.eval,Literal.eval] using (Bool.and_eq_true_iff.mp h₀).1

theorem needle_decode (b p q t : ℕ) (u : BitString r) :
    formula (needle b p q t u) =
      (pins b u ++ filler (p+1) (q+1)) ++ QGCT.Catalog.Split.pad t := by
  rw [needle,header_prefix,← List.append_nil (tiles _ _ _),tiles_read]
  simp [parse,frames_nil]

theorem needle_length (u : BitString r) (hr : r ≤ 2^b) :
    (needle b p q t u).length = extent b r p q t := by
  rw [needle,List.length_append,header,packed_length _ hr,tiles_length,extent]

theorem needle_yes (u : BitString r) (hb : 1 ≤ b) :
    needle b p q t u ∈ sat.language := by
  have hs := packed_yes (p := p+1) (q := q+1) u hb
  rw [semantics] at hs ⊢
  obtain ⟨τ,hτ⟩ := hs
  rw [formula,packed_decode] at hτ
  rw [needle_decode]
  refine ⟨τ,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨hτ,QGCT.Catalog.Split.eval_pad τ ?_ _⟩
  rw [CNF.eval_append,Bool.and_eq_true] at hτ
  exact (header_fixes _ _ _ hτ.2).1


theorem needle_isolated (b p q t : ℕ) (u : BitString r) (hk : k < 8*t) :
    ∃ F : BitString (k+1) → Word, Isolated F (needle b p q t u) := by
  let h := header b p q u
  refine ⟨fun z => h ++ tiles z 0 t,append_layout (constant_layout h k)
    (tiles_layout k 0 t) (n := h.length) (fun _ => rfl),fun z => ?_,?_,fun z hz => ?_⟩
  · simp only [needle,List.length_append,tiles_length,h]
  · have ht (m d a : ℕ) : tiles (on d) a m = tiles (on (8*t)) a m := by
      induction m generalizing a with
      | zero => rfl
      | succ m ih => rw [tiles,tiles,adjust_on,adjust_on,ih]
    exact congrArg (h ++ ·) (ht t _ _)
  rw [semantics]
  rintro ⟨τ,hτ⟩
  rw [header_prefix,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true] at hτ
  obtain ⟨h₀,h₁⟩ := header_fixes _ _ _ hτ.1.2
  have ht := hτ.2
  rw [← List.append_nil (tiles _ _ _)] at ht
  apply hz
  funext i
  have he := tiles_check z _ _ _ τ h₀ h₁ ht i.val (by omega) (by omega)
  simpa [switches,i.isLt,on] using he

theorem needle_separated (hb : 1 ≤ b) (hr : r ≤ 2^b) :
    Separated (fun u : BitString r => needle b p q t u) (extent b r p q t) := by
  refine ⟨fun u => needle_length u hr,fun u => needle_yes u hb,?_⟩
  intro u v w hu hv
  let A (z : BitString r) := SAT.assignment (formula (needle b p q t z)) (List.ofFn w)
  have read (z : BitString r) (hz : Relay.row _ (needle b p q t z) w = true) (i : Fin r) :
      A z (2^b+i.val) = z i := by
    have he : CNF.eval (A z) (formula (needle b p q t z)) = true := hz
    rw [needle_decode,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,
      Bool.and_eq_true,pins,eval_series] at he
    exact (eval_atom ..).mp (he.1.1 i)
  have he : (pins b u).vars = (pins b v).vars := series_vars (fun _ => rfl)
  have ha (C D : CNF ℕ) : (C ++ D).vars = C.vars ++ D.vars := by simp [CNF.vars]
  ext i
  rw [← read u hu i,← read v hv i]
  simp only [A,SAT.assignment,needle_decode,ha,he]

end CloudGeometry

end QGCT.Cycles
