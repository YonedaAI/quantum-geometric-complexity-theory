module

public import QGCT.Invariants.Balance

/-!
# Degree obstruction for simultaneous conjugation

No generation theorem for the invariant ring is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

abbrev Form (W : Type*) := MvPolynomial (Bool × W × W) ℂ
abbrev Operator (W : Type*) := Matrix W W ℂ

variable {W : Type*}

def coords (A B : Operator W) : Bool × W × W → ℂ
  | (false,i,j) => A i j
  | (true,i,j) => B i j

def measure (A B : Operator W) := eval (coords A B)

variable [Fintype W] [DecidableEq W]

def change (G : GL W ℂ) (M : Operator W) := G.val * M * (G⁻¹).val

def Invariant (f : Form W) :=
  ∀ (G : GL W ℂ) (A B : Operator W), measure (change G A) (change G B) f = measure A B f

def gauge (h : W → ℕ) : GL W ℂ :=
  Matrix.GeneralLinearGroup.diagonal (fun i => Units.mk0 (2 ^ h i) (by positivity))

theorem gauge_entry (h : W → ℕ) (M : Operator W) (i j : W) :
    change (gauge h) M i j = 2 ^ h i / 2 ^ h j * M i j := by
  rw [change,gauge,← map_inv]
  simp only [GeneralLinearGroup.coe_diagonal_apply,mul_diagonal,diagonal_mul,Pi.inv_apply,
    Units.val_inv_eq_inv_val,Units.val_mk0,div_eq_mul_inv]
  ring

variable {f : Form W} {d : ℕ} {A B C : Operator W}

theorem Invariant.hidden (hf : Invariant f) (hd : f.totalDegree ≤ d)
    (h : W → ℕ) (ha : ∀ i j, A i j ≠ 0 → h i ≤ h j + 1)
    (hb : ∀ i j, B i j ≠ 0 ∨ C i j ≠ 0 → h i ≤ h j + 1)
    (hc : ∀ i j, B i j ≠ C i j → h i + d ≤ h j) :
    measure A B f = measure A C f := by
  apply blind (a := fun v => h v.2.1) (b := fun v => h v.2.2) _ hd
  · rintro ⟨b,i,j⟩
    cases b
    · simpa only [coords,or_self] using ha i j
    · exact hb i j
  · rintro ⟨b,i,j⟩
    cases b
    · exact fun hn => False.elim (hn rfl)
    · exact hc i j
  intro z
  let M : Operator W := .of fun i j => z (false,i,j)
  let N : Operator W := .of fun i j => z (true,i,j)
  have he : coords M N = z := by
    funext ⟨b,_,_⟩
    cases b <;> rfl
  have he' : coords (change (gauge h) M) (change (gauge h) N) =
      (fun i : Bool × W × W => factor (fun v => h v.2.1) (fun v => h v.2.2) i * z i) := by
    funext ⟨b,i,j⟩
    cases b <;> exact gauge_entry h _ i j
  simpa only [measure,he,he'] using hf (gauge h) M N

end QGCT.Invariants
