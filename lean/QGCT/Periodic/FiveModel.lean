module

public import QGCT.Periodic.FiveCounts
public import QGCT.Periodic.FiveBound

/-!
# The sharp five-degree model

Replace full cycles by primitive components of orders four and thirty.
The dimension saved is exactly one per primitive necklace of length three.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

def reduced (x d : ℕ) : ℤ :=
  ((x + triples x : ℕ) : ℤ) * block 1 d +
  ((triples x - pairs x : ℕ) : ℤ) * primitive 4 d +
  ((quads x + pairs x - triples x : ℕ) : ℤ) * block 4 d +
  ((quints x - triples x : ℕ) : ℤ) * block 5 d +
  (triples x : ℤ) * primitive 30 d

theorem reduced_exists (x : ℕ) : Realizes 60 (reduced x) := by
  have ha := (Realizes.cycle (by decide : 0 < 1) (by decide : 1 ∣ 60)).copies (x + triples x)
  have hb := (Realizes.component (by decide : 0 < 4) (by decide : 4 ∣ 60)).copies
    (triples x - pairs x)
  have hc := (Realizes.cycle (by decide : 0 < 4) (by decide : 4 ∣ 60)).copies
    (quads x + pairs x - triples x)
  have hd := (Realizes.cycle (by decide : 0 < 5) (by decide : 5 ∣ 60)).copies
    (quints x - triples x)
  have he := (Realizes.component (by decide : 0 < 30) (by decide : 30 ∣ 60)).copies
    (triples x)
  exact (((ha.add hb).add hc).add hd).add he

theorem reduced_table (x : ℕ) :
    3 * reduced x 0 = -5 * (x : ℤ) + 2 * (x^3 : ℕ) + 3 * (x^4 : ℕ) + 3 * (x^5 : ℕ) ∧
    reduced x 1 = x ∧ reduced x 2 = (x^2 : ℕ) ∧ reduced x 3 = (x^3 : ℕ) ∧
    reduced x 4 = (x^4 : ℕ) ∧ reduced x 5 = (x^5 : ℕ) := by
  obtain ⟨ha,hb,hc,hd⟩ := counts x
  obtain ⟨he,hf,hg⟩ := supplies x
  have hh : triples x ≤ quads x + pairs x := by omega
  unfold reduced
  simp only [show primitive 4 0 = 2 by decide +kernel,
    show primitive 4 1 = 0 by decide +kernel,
    show primitive 4 2 = -2 by decide +kernel,
    show primitive 4 3 = 0 by decide +kernel,
    show primitive 4 4 = 2 by decide +kernel,
    show primitive 4 5 = 0 by decide +kernel,
    show primitive 30 0 = 8 by decide +kernel,
    show primitive 30 1 = -1 by decide +kernel,
    show primitive 30 2 = 1 by decide +kernel,
    show primitive 30 3 = 2 by decide +kernel,
    show primitive 30 4 = 1 by decide +kernel,
    show primitive 30 5 = 4 by decide +kernel,
    Int.natCast_sub he,Int.natCast_sub hh,Int.natCast_sub hg]
  norm_num [block]
  simp only [← Nat.cast_pow]
  omega

theorem reduced_window (x : ℕ) {d : ℕ} (hd : 0 < d) (hl : d ≤ 5) :
    reduced x d = (x ^ d : ℕ) := by
  obtain ⟨_,a,b,c,e,f⟩ := reduced_table x
  interval_cases d <;> first | simpa only [pow_one] using a | exact b | exact c | exact e | exact f

end QGCT.Periodic
