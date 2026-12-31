module

public import QGCT.Langlands.ArithmeticCycles

/-!
# Recovering the original matrices from cyclic tensor induction

For a cyclic group the coset permutation of the generator consists of
one cycle. Contracting the induced matrix along this cycle with the two
endpoints left open gives the original generator matrix. Thus equality
in the labeled tensor basis forces equality of the original maps, even
if different sections were used. This applies over every commutative
semiring.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.Langlands.Arithmetic

variable {W R : Type*} [Fintype W] [DecidableEq W] [CommSemiring R]

/-- The ordered matrix product is determined by the full tensor of
entries, including an optional scalar factor. -/
theorem contract_path {n : ℕ} (A B : Fin n → Matrix W W R) (a b : R)
    (h : ∀ x y : Fin n → W, a * ∏ i, A i (x i) (y i) = b * ∏ i, B i (x i) (y i)) :
    a • (List.ofFn A).prod = b • (List.ofFn B).prod := by
  induction n generalizing a b with
  | zero =>
    have he : a = b := by simpa using h Fin.elim0 Fin.elim0
    simp [he]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    ext x y
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      Matrix.mul_apply, Matrix.mul_apply, mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have ht := ih (fun i => A i.succ) (fun i => B i.succ) (a * A 0 x z) (b * B 0 x z)
      (fun u v => by
        have he := h (Fin.cons x u) (Fin.cons z v)
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at he
        simpa only [Fin.cons_zero, Fin.cons_succ, _root_.mul_assoc] using he)
    simpa only [Matrix.smul_apply, smul_eq_mul, _root_.mul_assoc] using
      congrArg (fun M : Matrix W W R => M z y) ht

variable {G : Type*} [Group G] {H : Subgroup G} {F : G}
    (hF : ∀ x, x ∈ Subgroup.zpowers F) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

include hF

omit [DecidableEq (G ⧸ H)] in
theorem cycleLength_generator (q : Cycles (inputSlots (G ⧸ H) F)) :
    cycleLength q = H.index := by
  have he := cycleLength_power H hF 1
  rw [pow_one F] at he
  simpa only [Nat.gcd_one_right, Nat.div_one, pow_one] using he q

omit [DecidableEq (G ⧸ H)] in
theorem transition_generator (s : CosetSection H) (q : Cycles (inputSlots (G ⧸ H) F)) :
    s.transition (F ^ cycleLength q) q.out = returnGenerator H hF := by
  have he := transition_power hF s 1
  rw [pow_one F] at he
  simpa only [Nat.gcd_one_right, Nat.div_one, pow_one] using he q

/-- A single generator matrix in the fixed ordered tensor basis recovers
the entire original homomorphism. -/
theorem equal_of_induce_generator (s t : CosetSection H) (ρ σ : H →* GL W R)
    (h : s.induce ρ F = t.induce σ F) : ρ = σ := by
  let q : Cycles (inputSlots (G ⧸ H) F) := Quotient.mk _ (QuotientGroup.mk (1 : G))
  have hb : Function.Bijective (slot q) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_injective q, ?_⟩
    rw [Fintype.card_fin, cycleLength_generator hF, Subgroup.index_eq_card, Fintype.card_eq_nat_card]
  let e := Equiv.ofBijective (slot q) hb
  have hp (u : CosetSection H) (τ : H →* GL W R) :
      (List.ofFn fun i => (τ (u.transition F (e i))).val).prod =
        (τ (returnGenerator H hF)).val := by
    have hh := (u.datum τ).cycleProduct_eq_return F q
    change (List.ofFn fun i => (τ (u.transition F (e i))).val).prod =
      (τ (u.transition (F ^ cycleLength q) q.out)).val at hh
    rwa [transition_generator hF] at hh
  rw [MonoidHom.eq_iff_eq_on_generator (returnGenerator_generates H hF)]
  apply Units.ext
  rw [← hp s, ← hp t]
  have hc := contract_path (fun i => (ρ (s.transition F (e i))).val)
    (fun i => (σ (t.transition F (e i))).val) 1 1 (fun x y => by
      have hh := congrArg (fun M : GL ((G ⧸ H) → W) R =>
        M.val (fun i => x (e.symm i)) (fun i => y (e.symm (F • i)))) h
      rw [CosetSection.induce_entry, CosetSection.induce_entry, ← e.prod_comp, ← e.prod_comp] at hh
      simpa only [Equiv.symm_apply_apply, smul_inv_smul, one_mul] using hh)
  simpa only [one_smul] using hc

theorem induce_injective (s : CosetSection H) :
    Function.Injective (fun ρ : H →* GL W R => s.induce ρ) :=
  fun ρ σ h => equal_of_induce_generator hF s s ρ σ (DFunLike.congr_fun h F)

end QGCT.Langlands.Arithmetic
