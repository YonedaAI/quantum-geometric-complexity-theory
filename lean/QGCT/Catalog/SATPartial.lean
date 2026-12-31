module

public import QGCT.Catalog.SATCoinMoves

/-!
# Discrepancy for partially valid rectangle partitions

Only valid records need to satisfy the rectangle law. Invalid
outputs give negative credit, including outputs outside the Boolean
alphabet. This avoids assuming that a randomized machine respects
the expected output format on every branch.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {α : Type} {j a q : ℕ}

structure Records (d : ℕ) (α : Type) where
  label : Point d → Bool × List α
  valid : Point d → Prop
  mix : ∀ {x y}, valid x → valid y → label x = label y →
    valid (x.1,y.2) ∧ label (x.1,y.2) = label x

namespace Records

variable (H : Records d α)

def gain (z : Point d) : ℝ :=
  if H.valid z then score (fun y => (H.label y).1) z else -1

def short (b j : ℕ) : Finset (Point d) :=
  univ.filter fun z => H.valid z ∧ b*(H.label z).2.length < j

theorem short_iff {z : Point d} :
    z ∈ H.short b j ↔ H.valid z ∧ b*(H.label z).2.length < j := by
  simp [short]

theorem block (b j : ℕ) (l : Bool × List α) :
    let R := (H.short b j).filter (fun z => H.label z = l)
    (∑ z ∈ R, H.gain z)^2 ≤ (R.card : ℝ)*2^d := by
  dsimp only
  have he (z) (hz : z ∈ (H.short b j).filter (fun z => H.label z = l)) :
      H.gain z = score (fun y => (H.label y).1) z := by
    rw [gain,ite_eq_left ((H.short_iff.mp (mem_filter.mp hz).1).1)]
  rw [sum_congr rfl he]
  apply bias (v := l.1)
  · intro x hx y hy
    obtain ⟨hx',h₁⟩ := mem_filter.mp hx
    obtain ⟨hy',h₂⟩ := mem_filter.mp hy
    obtain ⟨hu,hv⟩ := H.short_iff.mp hx'
    obtain ⟨hw,h⟩ := H.mix hu (H.short_iff.mp hy').1 (h₁.trans h₂.symm)
    exact mem_filter.mpr ⟨H.short_iff.mpr ⟨hw,by rw [h]; exact hv⟩,h.trans h₁⟩
  exact fun _ hz => congrArg Prod.fst (mem_filter.mp hz).2

theorem bias_bound (b j : ℕ) :
    (∑ z ∈ H.short b j, H.gain z)^2 ≤ (((H.short b j).image H.label).card : ℝ) *
      (((H.short b j).card : ℝ)*2^d) := by
  let A := H.short b j
  let F := A.image H.label
  let R (l) := A.filter (fun z => H.label z = l)
  have hF : ∀ z ∈ A, H.label z ∈ F := fun _ hz => mem_image_of_mem _ hz
  have hn : A.card = ∑ l ∈ F, (R l).card := card_eq_sum_card_fiberwise hF
  have he : ∑ z ∈ A, H.gain z = ∑ l ∈ F, ∑ z ∈ R l, H.gain z :=
    (sum_fiberwise_of_maps_to hF _).symm
  have hu := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun l => ∑ z ∈ R l, H.gain z)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hu
  rw [he]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hn,Nat.cast_sum,sum_mul]
  exact sum_le_sum (fun l _ => H.block b j l)

end Records


end Coins

end QGCT.Catalog.Split
