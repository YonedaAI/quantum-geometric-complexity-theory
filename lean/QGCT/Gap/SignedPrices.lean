module

public import QGCT.Gap.SignedDecode

/-!
# The complete price spectrum survives the two-bit encoding

Restricting wires to the 01 slice transfers any NOT-only price to
an invariant two-row price. Reading an invariant price on encoded
pools reverses this operation at the same integer gate budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c : ℕ} {S T : Pool n}
  {q : SubmodPrice (n+2) b} {p : SubmodPrice n b}

theorem ProfileInvariant.run_bound {d : ℕ} (hp : ProfileInvariant d p.value) (hb : 0 < b)
    (h : Run (invariantRules n d) {S} {T} c) : p.value T ≤ p.value S + c*b := by
  have hh := h.sound ((allows_exact.mpr hp).feasible (by decide) hb)
  simp only [load_single,scaledScore,Nat.cast_one,one_mul,score] at hh
  have hq : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne'] at hh
  exact_mod_cast hh

theorem read_step (hp : NotOnly p) (hb : 0 < b) (U : Pool (n+2)) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction (n+2)) (hv : ∀ i, v i ∈ U) :
    p.value (readPool (insert (applyGate o v) U)) ≤ p.value (readPool U) + b := by
  refine (hp.run hb (read_gate U o v hv)).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_right b (show notCost o ≤ 1 by cases o <;> simp)).trans (one_mul _).le

def readPrice {p : SubmodPrice n b} (hp : NotOnly p) (hb : 0 < b) :
    SubmodPrice (n+2) b where
  value U := p.value (readPool U)
  mono _ _ h := p.mono (read_mono n h)
  free := Nat.eq_zero_of_le_zero ((p.mono (read_inputs n)).trans hp.inversion.2.le)
  step := read_step hp hb
  submod U V := by
    rw [show readPool (U ∪ V) = readPool U ∪ readPool V from Set.image_union _ _ _]
    have hh := p.mono (Set.subset_inter (read_mono n (Set.inter_subset_left (s := U) (t := V)))
      (read_mono n Set.inter_subset_right))
    exact (Nat.add_le_add_left hh _).trans (p.submod _ _)

theorem readPrice_invariant (hp : NotOnly p) (hb : 0 < b) :
    ProfileInvariant 2 (readPrice hp hb).value := by
  intro U V hs
  apply hp.inversion.1
  intro x
  have he (W : Pool (n+2)) : profile x (readPool W) = profile (face ∘ x) W := by
    rw [profile,readPool,Set.image_image]
    rfl
  rw [he,he,hs]

@[simp] theorem readPrice_signed (hp : NotOnly p) (hb : 0 < b) (S : Pool n) :
    (readPrice hp hb).value (signedPool S) = p.value S := by
  simp only [readPrice,read_signedPool]

theorem signedWork_value (q : SubmodPrice (n+2) b) (S : Pool n) :
    q.value (signedWork S) = q.value (signedPool S) := by
  have hh := q.submod (inputs (n+2)) (signedPool S)
  rw [q.free,zero_add] at hh
  exact le_antisymm ((Nat.le_add_right _ _).trans hh) (q.mono Set.subset_union_right)

theorem encoded_step (hq : ProfileInvariant 2 q.value) (hb : 0 < b)
    (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    q.value (signedPool (insert (applyGate o v) S)) ≤ q.value (signedPool S) + notCost o*b := by
  simpa only [signedWork_value] using hq.run_bound hb (signedWork_gate S o v hv)

def encodedPrice {q : SubmodPrice (n+2) b} (hq : ProfileInvariant 2 q.value) (hb : 0 < b) :
    SubmodPrice n b where
  value S := q.value (signedPool S)
  mono _ _ h := q.mono (Set.image_mono h)
  free := by
    apply Nat.eq_zero_of_le_zero
    exact (q.mono (signed_inputs n)).trans ((hq.hull_eq _).trans q.free).le
  submod S T := by
    rw [show signedPool (S ∪ T) = signedPool S ∪ signedPool T from Set.image_union _ _ _]
    have h : signedPool (S ∩ T) ⊆ signedPool S ∩ signedPool T :=
      Set.subset_inter (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_right)
    exact (Nat.add_le_add_left (q.mono h) _).trans (q.submod _ _)
  step S o v hv := by
    refine (encoded_step hq hb S o v hv).trans (Nat.add_le_add_left ?_ _)
    exact (Nat.mul_le_mul_right b (show notCost o ≤ 1 by cases o <;> simp)).trans (one_mul _).le

theorem encodedPrice_notOnly (hq : ProfileInvariant 2 q.value) (hb : 0 < b) :
    NotOnly (encodedPrice hq hb) := encoded_step hq hb

theorem signed_spectrum (hb : 0 < b) :
    (∃ q : SubmodPrice (n+2) b, ProfileInvariant 2 q.value ∧
      ∀ S, q.value (signedPool S) = p.value S) ↔ NotOnly p := by
  constructor
  · rintro ⟨q,hq,he⟩ S o v hv
    simpa only [he] using encoded_step hq hb S o v hv
  intro hp
  exact ⟨readPrice hp hb,readPrice_invariant hp hb,readPrice_signed hp hb⟩

theorem signed_value_iff (hb : 0 < b) (S : Pool n) (k : ℕ) :
    (∃ q : SubmodPrice (n+2) b, ProfileInvariant 2 q.value ∧ q.value (signedPool S) = k) ↔
    (∃ p : SubmodPrice n b, NotOnly p ∧ p.value S = k) := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact ⟨encodedPrice hq hb,encodedPrice_notOnly hq hb,he⟩
  rintro ⟨p,hp,he⟩
  exact ⟨readPrice hp hb,readPrice_invariant hp hb,(readPrice_signed hp hb S).trans he⟩

end QGCT.Gap.Slices
