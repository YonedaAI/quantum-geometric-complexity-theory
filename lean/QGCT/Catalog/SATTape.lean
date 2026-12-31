module

public import QGCT.Catalog.SATCut
public import CslibFrontier.Computability.Machines.Turing.SingleTape.FoolingSet

/-!
# A quadratic time lower bound on single-tape SAT deciders

The two opposing units reject exactly the diagonal. At every boundary
inside the common padding, the single-tape crossing sequences of all
these rejecting words must differ. The crossing-sequence theorem of
CSLib converts this fact to a uniform all-length bound.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Cslib.Turing Cslib.Turing.SingleTapeTM

variable {Γ : Type} [Inhabited Γ] [Fintype Γ] {M : SingleTapeTM Γ}
  {ι : Bool → Γ} {yes : Γ} {T : ℕ → ℕ} {L : Language Bool}

def diagonal (d : ℕ) : Finset (Name d × Name d) :=
  Finset.univ.image fun i => (i,i)

theorem diagonal_size (d : ℕ) : (diagonal d).card = 2^d := by
  rw [diagonal,Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
    Finset.card_univ,Fintype.card_fin]

theorem diagonal_test (d : ℕ) :
    Communication.IsFoolingSet (fun i j => decide (i ≠ j)) false (diagonal d) := by
  simp only [Communication.IsFoolingSet,diagonal,Finset.mem_image]
  constructor
  · rintro _ ⟨_,_,rfl⟩
    simp
  rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ h _
  simpa using h

def stateBits (M : SingleTapeTM Γ) := Nat.clog 2 (Fintype.card M.State + 2)

theorem Table.crossings (h : Table L d p) (hdec : M.DecidesByHeadInTime ι L yes T)
    (hd : 2 * stateBits M ≤ d) :
    (11*p+1) * d ≤ 4 * stateBits M * T (span d p) := by
  have he : ∀ i j : Name d, head i ++ middle p ++ tail j ∈ L ↔ decide (i ≠ j) = true :=
    fun i j => (h i j).trans decide_eq_true_iff.symm
  have hh := crossing_foolingSet_bit_bound hdec (diagonal_test d) head (middle p) tail
    he (fun i _ => head_length i.1) (fun i _ => sample_length p i.1 i.2) d hd (diagonal_size d).ge
  rw [middle_length] at hh
  exact hh

theorem Table.quadratic (h : Table L d p) (hdec : M.DecidesByHeadInTime ι L yes T)
    (he : span d p = m) (hd : m ≤ 64*d) (hp : m ≤ 22*p) (hs : 128*stateBits M ≤ m) :
    m^2 ≤ 512 * stateBits M * T m := by
  have hc := h.crossings hdec (by omega)
  rw [he] at hc
  calc
    m^2 = m*m := pow_two m
    _ ≤ (2*(11*p+1)) * (64*d) := Nat.mul_le_mul (by omega) hd
    _ = 128*((11*p+1)*d) := by ring
    _ ≤ 128*(4 * stateBits M * T m) := Nat.mul_le_mul_left _ hc
    _ = 512 * stateBits M * T m := by ring

theorem match_time {i : ℕ} (h : Matches sat m i)
    (hdec : M.DecidesByHeadInTime ι (Uniform.Search.base i) yes T)
    (hm : 854 ≤ m) (hs : 128*stateBits M ≤ m) :
    m^2 ≤ 512 * stateBits M * T m := by
  obtain ⟨d,p,he,hd,hp⟩ := many_cuts (m := m) (by omega)
  exact (matches_table h he.le).quadratic hdec he (by omega) hp hs

theorem sat_time (hdec : M.DecidesByHeadInTime ι sat.language yes T)
    (hm : 854 ≤ m) (hs : 128*stateBits M ≤ m) :
    m^2 ≤ 512 * stateBits M * T m := by
  obtain ⟨d,p,he,hd,hp⟩ := many_cuts (m := m) (by omega)
  exact (sat_table d p).quadratic hdec he (by omega) hp hs

end QGCT.Catalog.Split
