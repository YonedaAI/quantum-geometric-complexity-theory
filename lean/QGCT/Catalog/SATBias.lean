module

public import QGCT.Catalog.SATParityRecord
public import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles

/-!
# Correlation on a finite collection of crossing records

Each record gives one monochromatic rectangle of candidate answers.
Lindsey's inner-product inequality bounds its signed SAT bias. The
rectangles are disjoint, so Cauchy–Schwarz recovers a square-root
dependence on the number of records.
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

namespace Parity

open Matrix

variable {q : ℕ}

open Cslib.BitString (signVal)

def target (z : Point d) := z.1 ⬝ᵥ z.2

def score (g : Point d → Bool) (z : Point d) := signVal (g z) * signVal (target z)

def total (g : Point d → Bool) := ∑ z, score g z

def population (d : ℕ) : ℝ := Fintype.card (Point d)

theorem population_eq (d : ℕ) : population d = (2:ℝ)^d * 2^d := by
  simp [population,Point,BitString]

theorem population_pos (d : ℕ) : 0 < population d := by rw [population_eq]; positivity

theorem score_eq (g : Point d → Bool) (z : Point d) :
    score g z = if g z = target z then 1 else -1 := by
  unfold score
  cases g z <;> cases target z <;> norm_num [signVal]

theorem score_le (g : Point d → Bool) (z : Point d) : score g z ≤ 1 := by
  rw [score_eq]; split <;> norm_num

theorem rectangle {A : Finset (Point d)}
    (hm : ∀ x ∈ A, ∀ y ∈ A, (x.1,y.2) ∈ A) :
    A = (A.image Prod.fst) ×ˢ (A.image Prod.snd) := by
  ext ⟨x,y⟩
  constructor
  · intro h
    exact mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  intro h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨u,hu,he⟩ := mem_image.mp hx
  obtain ⟨v,hv,hf⟩ := mem_image.mp hy
  change u.1 = x at he
  change v.2 = y at hf
  subst x y
  exact hm u hu v hv

theorem bias {A : Finset (Point d)} {g : Point d → Bool} {v : Bool}
    (hm : ∀ x ∈ A, ∀ y ∈ A, (x.1,y.2) ∈ A) (hg : ∀ z ∈ A, g z = v) :
    (∑ z ∈ A, score g z)^2 ≤ (A.card : ℝ)*2^d := by
  have he (z) (hz : z ∈ A) : score g z = signVal v * signVal (target z) := by
    rw [score,hg z hz]
  have hs : signVal v^2 = 1 := by cases v <;> norm_num [signVal]
  rw [sum_congr rfl he,← mul_sum,mul_pow,hs,one_mul,rectangle hm,sum_product,card_product]
  push_cast
  have hh := BitString.sq_sum_signVal_dotProduct_le
    (A.image Prod.fst) (A.image Prod.snd)
  rw [Fintype.card_fin] at hh
  exact hh

variable {g : Point d → Bool} (H : Panel M p q g T S)

def Panel.closed (r : Mark p q) (A : Finset (Point d)) :=
  ∀ z ∈ A, ∀ y, H.stamp r y = H.stamp r z → y ∈ A

theorem Panel.block (r : Mark p q) {A : Finset (Point d)} (hc : H.closed r A)
    (l : Stamp k Q T S) :
    let R := A.filter (fun z => H.stamp r z = l)
    (∑ z ∈ R, score g z)^2 ≤ (R.card : ℝ)*2^d := by
  apply bias (v := l.1)
  · intro x hx y hy
    obtain ⟨hx',h₁⟩ := mem_filter.mp hx
    obtain ⟨_,h₂⟩ := mem_filter.mp hy
    have he := H.mix r (h₁.trans h₂.symm)
    exact mem_filter.mpr ⟨hc x hx' _ he,he.trans h₁⟩
  exact fun _ hz => congrArg Prod.fst (mem_filter.mp hz).2

theorem Panel.bias_bound (r : Mark p q) {A : Finset (Point d)} (hc : H.closed r A) :
    (∑ z ∈ A, score g z)^2 ≤ ((A.image (H.stamp r)).card : ℝ) *
      ((A.card : ℝ)*2^d) := by
  let F := A.image (H.stamp r)
  let R (l) := A.filter (fun z => H.stamp r z = l)
  have hF : ∀ z ∈ A, H.stamp r z ∈ F := fun _ hz => mem_image_of_mem _ hz
  have hn : A.card = ∑ l ∈ F, (R l).card := card_eq_sum_card_fiberwise hF
  have he : ∑ z ∈ A, score g z = ∑ l ∈ F, ∑ z ∈ R l, score g z :=
    (sum_fiberwise_of_maps_to hF _).symm
  have hu := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun l => ∑ z ∈ R l, score g z)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hu
  rw [he]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [hn,Nat.cast_sum,sum_mul]
  exact sum_le_sum (fun l _ => H.block r hc l)

end Parity

end QGCT.Catalog.Split
