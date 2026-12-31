module

public import QGCT.Quantum.NonlinearInformation

/-!
# Recording all affine profiles forced by compressed Boolean traces
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

variable [Fintype I] {K : Type} {θ : (I → Bool) → K} {h d : ℕ}

/-- Determinacy of an ordinary bit by the original code. -/
def Reads (θ : (I → Bool) → K) (P : (I → Bool) → Bool) :=
  ∀ x y, θ x = θ y → P x = P y

def controlled (θ : (I → Bool) → K) :=
  univ.filter fun Q => Affine Q ∧ volume I ≤ 4*(visible θ Q).card

lemma controlled_mem (h : Reads θ P) (Q : Profile P b) : Q.val ∈ controlled θ := by
  obtain ⟨a,u,v⟩ := Q.property
  exact mem_filter.mpr ⟨mem_univ _,a,u.trans
    (Nat.mul_le_mul_left _ (card_le_card (visible_of_frozen v h)))⟩

def extra (θ : (I → Bool) → K) (S : Finset ((I → Bool) → Bool)) (x : I → Bool) :
    K × (↥S → Bool) := (θ x,fun Q => Q.val x)

lemma extra_reads (hs : Separates S (controlled θ)) (hp : Reads θ P)
    (e : extra θ S x = extra θ S y) : legend P x = legend P y := by
  have hu : ∀ Q ∈ S, Q x = Q y := fun _ h => congrFun (congrArg Prod.snd e) ⟨_,h⟩
  have hv (b : Bool) : code P b x = code P b y :=
    code_iff.mpr (fun Q => hs _ _ hu _ (controlled_mem hp Q))
  exact Prod.ext (hp _ _ (congrArg Prod.fst e)) (Prod.ext (hv false) (hv true))

variable [Fintype K]

/-- h bits determine the root bits. At most another 4h bits then
determine their complete legends, simultaneously over all such roots. -/
theorem compress (θ : (I → Bool) → K) (he : Price θ h) :
    ∃ S : Finset ((I → Bool) → Bool), Nonempty (Price (extra θ S) (5*h)) ∧
      ∀ P, Reads θ P → ∀ x y, extra θ S x = extra θ S y → legend P x = legend P y := by
  obtain ⟨S,hs,hi,hf⟩ := basis (controlled θ) (fun _ e => (mem_filter.mp e).2.1)
  have hc : S.card ≤ 4*h := independent_bound (θ:=θ) hi he fun _ e => (mem_filter.mp (hs e)).2.2
  refine ⟨S,?_,fun _ hp _ _ e => extra_reads hf hp e⟩
  rw [show 5*h = h+4*h by omega]
  refine ⟨he.append (fun x (Q : ↥S) => Q.val x) ?_⟩
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) hc


end QGCT.Quantum.Nonlinear
