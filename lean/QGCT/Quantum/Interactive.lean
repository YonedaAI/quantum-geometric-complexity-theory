module

public import QGCT.Quantum.TensorBorn

/-!
# Interactive quantum communication with initial entanglement

The model is closed under arbitrary local isometries and transfers
of finite registers in either direction. For a lower bound we allow
all isometric sections with at most 2^q crossing labels. This enlargement
allows arbitrary coherent interaction and arbitrary private dimensions.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexOrder

namespace QGCT.Quantum.TensorCut

variable {X Y A B C D I J : Type*} {T : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I] [Fintype J]
    [Fintype T] {q r : ℕ}

def Protocol (q : ℕ) (F : X → Y → Matrix A B ℂ → Matrix C D ℂ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (U : Section ℂ X Y A B C D T),
    U.Preserves ∧ Fintype.card T ≤ 2^q ∧ F = U.act

namespace Protocol

theorem local_step [DecidableEq A] [DecidableEq B]
    (L : X → Matrix C A ℂ) (R : Y → Matrix B D ℂ)
    (hL : ∀ x, (L x)ᴴ * L x = 1) (hR : ∀ y, R y * (R y)ᴴ = 1) :
    Protocol 0 (fun x y M => L x * M * R y) :=
  ⟨Unit,inferInstance,_,Section.pair_preserves L R hL hR,by simp,
    by funext x y M; rw [Section.pair_act]⟩

theorem send (hT : Fintype.card T ≤ 2^q) :
    Protocol q (fun (_ : X) (_ : Y) (M : Matrix (A × T) B ℂ) =>
      Matrix.of fun a (p : T × B) => M (a,p.1) p.2) := by
  classical
  refine ⟨T,inferInstance,Section.send,Section.send_preserves,hT,?_⟩
  funext x y M
  ext a ⟨t,b⟩
  rw [Section.send_act]
  rfl

theorem receive (hT : Fintype.card T ≤ 2^q) :
    Protocol q (fun (_ : X) (_ : Y) (M : Matrix A (T × B) ℂ) =>
      Matrix.of fun (p : A × T) b => M p.1 (p.2,b)) := by
  classical
  refine ⟨T,inferInstance,Section.receive,Section.receive_preserves,hT,?_⟩
  funext x y M
  ext ⟨a,t⟩ b
  rw [Section.receive_act]
  rfl

variable {F : X → Y → Matrix A B ℂ → Matrix C D ℂ}

theorem chain {G : X → Y → Matrix C D ℂ → Matrix I J ℂ}
    (h : Protocol q F) (h' : Protocol r G) :
    Protocol (q+r) (fun x y M => G x y (F x y M)) := by
  obtain ⟨T,_,U,hU,hT,rfl⟩ := h
  obtain ⟨S,_,V,hV,hS,rfl⟩ := h'
  refine ⟨S × T,inferInstance,U.thenDo V,hU.chain hV,?_,?_⟩
  · rw [Fintype.card_prod,pow_add,mul_comm]
    exact Nat.mul_le_mul hT hS
  funext x y M
  rw [Section.act_then]

variable [DecidableEq D] [Fintype X] [Fintype Y]

theorem exact_ranks (h : Protocol q F)
    (M : J → Matrix A B ℂ) (hn : ∑ j, mass (M j) = 1)
    (E : Y → Matrix D D ℂ) (hE : ∀ y, (E y).PosSemidef ∧ (1-E y).PosSemidef)
    (f : X → Y → Bool)
    (hc : ∀ x y, ∑ j, rightBorn (F x y (M j)) (E y) = if f x y then 1 else 0) :
    (Matrix.of (fun x y => if f x y then (1 : ℂ) else 0)).rank ≤ 2^(2*q) ∧
    (Matrix.of (fun x y => if !f x y then (1 : ℂ) else 0)).rank ≤ 2^(2*q) := by
  obtain ⟨T,_,U,hU,hT,rfl⟩ := h
  have hr : Fintype.card T ^ 2 ≤ 2^(2*q) := by
    rw [mul_comm 2 q,pow_mul]
    exact Nat.pow_le_pow_left hT 2
  refine ⟨(U.exact_rank hU M hn E hE f hc).trans hr,?_⟩
  refine (U.exact_rank hU M hn (fun y => 1-E y) (fun y =>
    ⟨(hE y).2,by simpa using (hE y).1⟩) (fun x y => !f x y) ?_).trans hr
  intro x y
  simp_rw [born_complement]
  rw [sum_sub_distrib,hc]
  simp only [mass] at hn ⊢
  simp_rw [hU x y]
  rw [hn]
  cases f x y <;> simp

end Protocol

end QGCT.Quantum.TensorCut
