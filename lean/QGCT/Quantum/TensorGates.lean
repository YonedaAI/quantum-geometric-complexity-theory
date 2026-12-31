module

public import QGCT.Quantum.TensorAdjoint

/-!
# Local gates and message transfers across a cut

The left party holds the row register, the right party the column
register. Moving a message register changes its owner by reassociation
of the basis indices. Both directions have the same bond dimension.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace QGCT.Quantum.TensorCut.Section

variable {K X Y A B C D T : Type*} [Field K]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype T]

def pair (L : X → Matrix C A K) (R : Y → Matrix B D K) : Section K X Y A B C D Unit where
  left x _ := L x
  right y _ := R y

omit [Fintype C] [Fintype D] in
theorem pair_act (L : X → Matrix C A K) (R : Y → Matrix B D K)
    (x : X) (y : Y) (M : Matrix A B K) :
    (pair L R).act x y M = L x * M * R y := by simp [act,pair]

theorem pair_preserves [StarRing K] [DecidableEq A] [DecidableEq B]
    (L : X → Matrix C A K) (R : Y → Matrix B D K)
    (hL : ∀ x, (L x)ᴴ * L x = 1) (hR : ∀ y, R y * (R y)ᴴ = 1) :
    (pair L R).Preserves := by
  intro x y M N
  rw [duality,pair_act]
  change trace (Mᴴ * ((pair (fun x => (L x)ᴴ) (fun y => (R y)ᴴ)).act x y _)) = _
  rw [pair_act,← Matrix.mul_assoc (L x)ᴴ,← Matrix.mul_assoc (L x)ᴴ,hL,Matrix.one_mul,
    Matrix.mul_assoc N,hR,Matrix.mul_one]

variable [DecidableEq T]

def send : Section K X Y (A × T) B A (T × B) T where
  left _ t := Matrix.of fun a p => if p.2 = t then
    (by classical exact if a = p.1 then 1 else 0) else 0
  right _ t := Matrix.of fun b p => if p.1 = t then
    (by classical exact if b = p.2 then 1 else 0) else 0

theorem send_act (x : X) (y : Y) (M : Matrix (A × T) B K) (a : A) (t : T) (b : B) :
    send.act x y M a (t,b) = M (a,t) b := by
  classical
  simp [act,send,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

variable [StarRing K]

def receive : Section K X Y A (T × B) (A × T) B T :=
  send.adj

theorem receive_act (x : X) (y : Y) (M : Matrix A (T × B) K) (a : A) (t : T) (b : B) :
    receive.act x y M (a,t) b = M a (t,b) := by
  classical
  simp [act,receive,adj,send,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,apply_ite]

theorem send_preserves : (send : Section K X Y (A × T) B A (T × B) T).Preserves := by
  intro x y M N
  rw [duality]
  change trace (Mᴴ * (receive.act x y _)) = _
  have he : receive.act x y (send.act x y N) = N := by
    ext ⟨a,t⟩ b
    rw [receive_act,send_act]
  rw [he]

theorem receive_preserves : (receive : Section K X Y A (T × B) (A × T) B T).Preserves := by
  intro x y M N
  have hd : ((receive : Section K X Y A (T × B) (A × T) B T).adj) = send := by
    simp [receive,adj,send]
  rw [duality,hd]
  have he : send.act x y (receive.act x y N) = N := by
    ext a ⟨t,b⟩
    rw [send_act,receive_act]
  rw [he]

end QGCT.Quantum.TensorCut.Section
