module

public import QGCT.Spectral.SwitchLaw
import CslibFrontier.Tactic.PolyTime

/-!
# Beyond every computable observation budget

A clock hidden in the address cannot be longer than that address.
This turns an undecidable delay into uniform smallness of all
positive-order moments, with a doubly exponential bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison

open Turing.MultiTapeTM.Universal
open scoped InnerProductSpace ENNReal

namespace Switch


theorem late {b : Word → ℕ} (hb : IsComputable b encBits encUnary) :
    ∃ d : Word, (decodeDesc d).Halts [] ∧ seen d (b d) = false := by
  by_contra! h
  have hp : ComputableInPolyTime (fun p : Word × ℕ => seen p.1 p.2)
      (encProd encBits encUnary) encBool := by
    polytime [seen]
  apply not_isDecidable_halts ([] : Word)
  apply isDecidable_iff.mpr
  refine ⟨_,hp.isComputable.comp ((isComputable_id encBits).prod hb),?_⟩
  intro d
  change (decodeDesc d).Halts [] ↔ seen d (b d) = true
  refine ⟨fun hd => Bool.eq_true_of_not_eq_false (h d hd),fun he => ?_⟩
  by_contra hn
  simp [not_seen hn] at he

theorem short (j B : ℕ) (hj : j < 2^B) : time (word j) ≤ B := by
  refine (MultiTapeTM.length_dropDelimited_le _).trans ((MultiTapeTM.length_dropDelimited_le _).trans
    ((MultiTapeTM.length_dropDelimited_le _).trans ?_))
  by_contra! hh
  have h := (Nat.pow_lt_pow_right (by decide : 1 < 2) hh).trans_le (two_pow_length_word_le j)
  omega

variable (s : Bool) (i : ℕ) {d : Word} {B : ℕ}

theorem silent (h : seen d B = false) (j : ℕ) (hj : j < 2^B) :
    value s i d j = 0 := by
  have he : seen d (time (word j)) ≠ true := by
    intro hh
    obtain ⟨t,ht,hy⟩ := (seen_iff _).mp hh
    have := (seen_iff (d := d) B).mpr ⟨t,ht.trans_le (short j B hj),hy⟩
    simp [h] at this
  simp [value,onGrid,L,he]

theorem small (h : seen d B = false) {n : ℕ} (hn : 0 < n) :
    stream s i d n ∈ Set.Icc 0 ((1/2 : ℝ)^(2^B : ℕ)) := by
  have he : moment (cut (2^B)) (value s i d) n = 0 := by
    rw [cut_eq]
    exact Finset.sum_eq_zero fun j hj => by
      rw [silent s i h _ (Finset.mem_range.mp hj),zero_pow hn.ne',mul_zero]
  simpa only [he,sub_zero,stream] using (data s i d).error (2^B) n

theorem no_budget :
    ∃ j, ComputableInPolyTime (fun p : Word × Word => triggered j p.1 p.2)
      (encProd encBits encBits) encBool ∧
      ∀ b : Word → ℕ, IsComputable b encBits encUnary →
      ∃ d, (∀ s, essential (op s j d) = 1 ∧ Index.Robust (stream s j d) ∧
        (∀ r < 2^(b d), value s j d r = 0) ∧
        ∀ n > 0, stream s j d n ∈ Set.Icc 0 ((1/2 : ℝ)^(2^(b d) : ℕ))) := by
  obtain ⟨j,hj⟩ := indexed (isDecidable_of_mem_EXP (E_subset_EXP diagonal_E))
  refine ⟨j,triggered_poly j,?_⟩
  intro b hb
  obtain ⟨d,hd,hl⟩ := late hb
  exact ⟨d,fun s =>
    ⟨diagonal_control (active hj hd) s,(Index.robust_iff _).2 ((free_iff s hj).2 hd),
    silent s j hl,fun _ hn => small s j hl hn⟩⟩

end Switch
end QGCT.Comparison
