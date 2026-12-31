module

public import QGCT.Quantum.SatTraceShadow

/-!
# The precise obstruction to promoting one subcube to unrestricted size
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K] {f : BooleanFunction (width p)} {C : DAG p}

/-- The exact price survives for every extension of this subcube. -/
theorem local_price (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (hf : Agrees p f) (hc : C.Computes interpretation (single f)) (hl : LowDegree K C m) :
    d ≤ ((width p+C.size).size+2) * m := by
  have hv : Adaptive f (marked p) (products K (C.program.trace interpretation) m) := by
    have he := hl (marked p) (by rw [card_marked];exact hn)
    unfold Circuit.Computes at hc
    simp_rw [hc,single_apply] at he
    exact he
  have hs := (adaptive_local h hd hf hv).trans (Submodule.finrank_map_le _ _)
  have hu := (hs.trans (products_dim _ _ _)).trans (monomial_count _ _)
  rw [wire_card] at hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu

variable {q : Program signature (288*m) k} {D : DAG q} {b c : ℕ}

theorem Good.local_power (hq : Good m q) (hm : 0 < m)
    {f : BooleanFunction (width q)} (hf : Agrees q f)
    (hc : D.Computes interpretation (single f)) (hl : LowDegree K D b)
    (hb : ((c+1)*(width q).size+3)*b < 96*m) :
    (width q)^c < D.size := by
  by_contra! hs
  have hp := local_price hq.2 (d:=96*m) (by omega) (by omega) hf hc hl
  have ht := poly_size (by have := hq.length.1;omega) hs
  have hu : (width q+D.size).size+2 ≤ (c+1)*(width q).size+3 := by omega
  exact hb.not_ge (hp.trans (Nat.mul_le_mul_right b hu))

/-- The degree obstruction alone cannot imply superpolynomial size. One
function agrees on the entire exhibited SAT subcube, has a linear ordinary
circuit, and still forces large degree in every polynomial implementation. -/
theorem barrier (c t : ℕ) :
    ∃ m k, ∃ q : Program signature (288*m) k, 0 < m ∧ Good m q ∧ t ≤ width q ∧
      Agrees q (shadow q) ∧
      (∃ C : DAG q, C.size ≤ 6*width q + 2 ∧ C.Computes interpretation (single (shadow q))) ∧
      ∀ (K : Type) [Field K] (D : DAG q), D.Computes interpretation (single (shadow q)) →
        D.size ≤ (width q)^c → ¬LowDegree K D (degreeAllowance (width q)) := by
  obtain ⟨m,k,q,hm,hq,ht,_⟩ := cofinal 0 (max t (2^(2^c)))
  obtain ⟨C,hs,hC⟩ := shadow_small q
  have hw := width_lower q
  refine ⟨m,k,q,hm,hq,(le_max_left _ _).trans ht,shadow_agrees q,⟨C,by omega,hC⟩,?_⟩
  intro K _ D hD hs hl
  exact hs.not_gt (hq.local_power hm (shadow_agrees q) hD hl
    (hq.degree_le hm ((le_max_right _ _).trans ht)))

/-- More generally, no predicate on the *output values restricted to this
subcube* can distinguish SAT from every linear-size circuit. -/
theorem subcube_barrier (p : Program signature n k)
    (P : BooleanFunction (width p) → Prop)
    (invariant : ∀ f g, (∀ s, f (word p s) = g (word p s)) → P f → P g)
    (hs : P (Prefix.sat.language.slice (width p))) :
    ∃ C : DAG p, C.size ≤ 6*k+2 ∧ P (fun u => C.eval interpretation u 0) := by
  obtain ⟨C,hc,he⟩ := shadow_small p
  refine ⟨C,hc,invariant _ _ ?_ hs⟩
  intro s
  rw [he,single_apply,Bool.eq_iff_iff]
  exact (shadow_agrees p s).symm

end QGCT.Quantum.SatTrace
