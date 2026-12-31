module

public import QGCT.Masking.QueryExpansion
public import QGCT.Masking.Differences
public import QGCT.Quantum.Measurement

/-!
# A controlled two-branch query

Each path uses one address, one branch bit, and a target bit set to
the plus or minus state. The plus state skips the phase, which lets
odd and even translated products use the same number of calls.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n : ℕ}

abbrev Basis (n : ℕ) := (BitString n × Bool) × Bool
abbrev Slot (n : ℕ) := Bool → Option (BitString n)

def addr (s : Slot n) (b : Bool) := (s b).getD (origin n)

def value (s : Slot n) (f : BooleanFunction n) (b : Bool) :=
  (s b).isSome && f (addr s b)

def frame (s : Slot n) (i : Basis n) : Basis n :=
  ((shift (addr s i.1.2) i.1.1,i.1.2),i.2)

theorem frame_inv (s : Slot n) : Function.Involutive (frame s) := by
  rintro ⟨⟨x,b⟩,z⟩
  simp [frame]

def tone (b : Bool) : ℂ := sign b

@[simp] theorem norm_tone (b : Bool) : ‖tone b‖ = 1 := by cases b <;> simp [tone,sign]

@[simp] theorem tone_sq (b : Bool) : tone b * tone b = 1 := by cases b <;> simp [tone,sign]

theorem tone_xor (b c : Bool) : tone (b ^^ c) = tone b * tone c := by
  cases b <;> cases c <;> simp [tone,sign]

def changeFrame (s : Slot n) (x : Space n Bool) : Space n Bool :=
  WithLp.toLp 2 fun i => tone ((s i.1.2).isSome && i.2) * x (frame s i)

theorem changeFrame_inv (s : Slot n) : Function.Involutive (changeFrame s) := by
  intro x
  apply PiLp.ext
  rintro ⟨⟨a,b⟩,y⟩
  simp [changeFrame,frame,← mul_assoc]

def carrier (s : Slot n) : Space n Bool ≃ₗᵢ[ℂ] Space n Bool where
  toFun := changeFrame s
  invFun := changeFrame s
  left_inv := changeFrame_inv s
  right_inv := changeFrame_inv s
  map_add' x y := by apply PiLp.ext; intro i; simp [changeFrame,mul_add]
  map_smul' c x := by apply PiLp.ext; intro i; simp [changeFrame,mul_left_comm]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    apply Fintype.sum_equiv ((frame_inv s).toPerm _)
    intro i
    change ‖changeFrame s x i‖^2 = ‖x (frame s i)‖^2
    simp [changeFrame]

def home (n : ℕ) (c : Bool → Bool) : Space n Bool :=
  WithLp.toLp 2 fun i => if i.1.1 = origin n then tone (c i.1.2)/2 else 0

theorem home_unit (n : ℕ) (c : Bool → Bool) : ‖home n c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  norm_num [Fintype.sum_prod_type_right,home,norm_div,apply_ite Norm.norm,ite_pow]

def packet (s : Slot n) (c : Bool → Bool) := carrier s (home n c)

theorem carrier_packet (s : Slot n) (c : Bool → Bool) :
    carrier s (packet s c) = home n c := changeFrame_inv _ _

theorem packet_unit (s : Slot n) (c : Bool → Bool) : ‖packet s c‖ = 1 := by
  rw [packet,LinearIsometryEquiv.norm_map,home_unit]

theorem packet_apply (s : Slot n) (c : Bool → Bool) (a : BitString n) (b z : Bool) :
    packet s c ((a,b),z) = if a = addr s b then
      tone ((s b).isSome && z) * (tone (c b) / 2) else 0 := by
  have he : shift (addr s b) a = origin n ↔ a = addr s b := by
    constructor
    · intro h
      have hh := congrArg (shift (addr s b)) h
      rw [shift_twice,shift_comm _ (origin n),shift_origin] at hh
      exact hh
    rintro rfl; exact shift_self _
  change changeFrame s (home n c) ((a,b),z) = _
  simp [changeFrame,frame,home,he,mul_ite]

theorem packet_oracle (s : Slot n) (c : Bool → Bool) (f : BooleanFunction n) :
    bitOracle Bool f (packet s c) = packet s (fun b => c b ^^ value s f b) := by
  apply PiLp.ext
  rintro ⟨⟨a,b⟩,z⟩
  rw [bitOracle_apply,packet_apply,packet_apply]
  split
  next he =>
    subst a
    rw [tone_xor,value]
    cases (s b).isSome <;> cases z <;> cases f (addr s b) <;> simp [tone,sign] <;> ring
  rfl

end Coherent

end QGCT.Masking
