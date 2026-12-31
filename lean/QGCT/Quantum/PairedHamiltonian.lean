module

public import QGCT.Quantum.PairedStructure

/-!
# A limiting coefficient of seventy-nine over twenty-six

Fourteen copies of the single-reader estimate, nine of the component estimate and two of the paired estimate cover the structural count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Promised (reserveCount depth)

open QGCT.Quantum.Escape (cut large_bound)
open QGCT.Quantum.Frontier

def cutoff (k : ℕ) :=
  Grove.cutoff k + k*(2*(reserveCount k+1)+4*budget (6*depth k+6)+2)

private lemma arithmetic {M N G S P J V n H U T F Q R : ℕ} (hm : k ≤ m)
    (hm' : k*m ≤ M) (he : N+m=M) (hh : k*(H+R) ≤ M)
    (h₀ : 4*k*N ≤ (k+1)*G+k*(4*S+25*P+Q+11*J+6*V+U+T+F+32*m+43))
    (h₁ : 2*(3*k*N+k*P)+k*Q ≤ 2*((k+55512)*G+196*N+k*R))
    (h₂ : 3*k*N+k*(P+J+V+S) ≤ (k+55512)*G+196*N+k*H)
    (h₃ : k*U ≤ 2*G) (h₄ : k*T ≤ G)
    (h₅ : F ≤ 9*n)
    (h₆ : 3*k*N+k*(P+V+n) ≤ (k+3084)*G+196*N) :
    79*k*M ≤ (26*k+915952)*G+5070*M := by
  have h₇ : 4*S+25*P+Q+11*J+6*V+U+T+F+32*m+43 ≤
      14*(P+J+V+S)+9*(P+V+n)+2*P+Q+U+T+32*m+43 := by omega
  have hm'' : m ≤ M := by omega
  linarith only [hm,hm',he,hh,h₀,h₁,h₂,h₃,h₄,h₆,hm'',Nat.mul_le_mul_left k h₇,
    congrArg (k*·) he,Nat.zero_le (k*R),Nat.zero_le M]

theorem rigid_size (f : Rigid A) (hs : ∀ p ∈ A, Tied p)
    (hk : 42 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    79*k*(m*m) ≤ (26*k+915952)*C.size+5070*(m*m) := by
  have hcutoff := (Nat.le_add_right _ _).trans hm
  have hlate := (Nat.le_add_left _ _).trans hm
  have he₀ : Escape.cutoff k ≤ m := by unfold Grove.cutoff at hcutoff;omega
  replace hm := he₀
  unfold Escape.cutoff at hm
  have cap := (Nat.le_add_left _ _).trans hm
  replace hm := (Nat.le_add_right _ _).trans hm
  unfold Promised.cutoff at hm
  have h₀ := (Nat.le_add_left _ _).trans hm
  have h₁ := (Nat.le_add_right _ _).trans hm
  have h₂ := (Nat.le_add_right _ _).trans h₁
  have h₃ := (Nat.le_add_right _ _).trans h₂
  have h₄ := (Nat.le_add_right _ _).trans h₃
  have hp : 0 < k := by omega
  have he : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have he' : k*(Beacon.late k m + reserve k m) ≤ m*m := by
    refine le_trans ?_ (Nat.mul_le_mul_right m hlate)
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold Beacon.late reserve
    linarith only [show 1 ≤ m by omega]
  have hh := Beacon.clean_count f.toPack hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂)) hc
  have hr := handled_count f (by omega) hc hp ((Nat.le_add_left _ _).trans h₃)
    (Nat.le_sub_one_of_lt ((Nat.le_add_left _ _).trans h₂))
  obtain ⟨t,ht,hcut⟩ := cut A hp
  have hs' : 2*(k+1)^t+2 < m := by
    have := Nat.pow_le_pow_right (show 0 < k+1 by omega) ht.le
    omega
  obtain ⟨n,hterm,hb⟩ := Grove.batch f hc hs' (by omega) hcutoff
  exact arithmetic h₄ (Nat.mul_le_mul_right m h₄) he he'
    (structure_count f (by omega) hc hs' hs) hr hh (large_bound C k) hcut hterm hb

theorem all_circuits (hk : 42 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    79*k*(m*m) ≤ (26*k+915952)*C.size+5070*(m*m) := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha,hs⟩ := tied_exists G (arcInputs m)
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by unfold cutoff Grove.cutoff Escape.cutoff Promised.cutoff at hm;omega) hg⟩
  rw [← he]
  exact rigid_size f hs hk hm hg

theorem minimum (hk : 42 ≤ k) (hm : cutoff k ≤ m) :
    79*k*(m*m) ≤ (26*k+915952)*
      complexity interpretation (single (directedHamiltonian m))+5070*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc



theorem explicit (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*27+1)*(m*m) ≤
      27*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega


end QGCT.Quantum.Paired
