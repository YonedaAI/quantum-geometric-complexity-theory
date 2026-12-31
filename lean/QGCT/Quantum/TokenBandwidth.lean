module

public import QGCT.Quantum.TokenEmbedding
public import QGCT.Quantum.DAGCut

/-!
# Two-way bandwidth from rejecting rectangles

The rejecting pairs (X, Xᶜ) of the intersection subproblem are
pairwise incompatible in a rejecting rectangle. The full two-way
transcript of a shared DAG defines such rectangles, even when wires
are reused and information alternates arbitrarily between the sides.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n m k : ℕ} {D : Finset (Fin (m*m))}

namespace Token

theorem EmbedsIntersection.rejecting {κ : Type*} [Fintype κ]
    (h : EmbedsIntersection D k)
    (hr : RectangleCover D (fun x => !directedHamiltonian m x) κ) :
    2^k ≤ Fintype.card κ := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨R,he,hcross⟩ := hr
  let z := fun X => mix D (x X) (x Xᶜ)
  have hz (X) : ∃ i, R i (z X) := by
    apply (he _).mp
    simp only [z,Bool.not_eq_true',← Bool.not_eq_true,hx,not_not]
    exact disjoint_compl_right
  choose label hl using hz
  have hsub (X Y) (hl' : label X = label Y) : X ⊆ Y := by
    have hr' := hcross _ _ _ (hl X) (hl'.symm ▸ hl Y)
    have hm : mix D (z X) (z Y) = mix D (x X) (x Yᶜ) := by
      funext i
      by_cases hi : i ∈ D <;> simp [z,mix,hi]
    have hn := (he _).mpr ⟨_,hr'⟩
    rw [hm] at hn
    have hd : Disjoint X (Yᶜ) := by
      by_contra h'
      simp [(hx _ _).mpr h'] at hn
    exact fun i hi => by_contra fun h' => disjoint_left.mp hd hi (mem_compl.mpr h')
  have hinj : Function.Injective label := fun X Y h =>
    Subset.antisymm (hsub X Y h) (hsub Y X h.symm)
  simpa using Fintype.card_le_of_injective label hinj

theorem rejecting_bits {q : ℕ} (hm : 32 ≤ m)
    (hr : RectangleCover D (fun x => !directedHamiltonian m x) (BitString q)) :
    small D ≤ 31*q := by
  obtain ⟨k,hk,h⟩ := embeds D hm
  have hle := h.rejecting hr
  simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hle
  exact hk.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle))

theorem balanced_rejecting_bits {q : ℕ} (hD : Balanced D) (hm : 32 ≤ m)
    (hr : RectangleCover D (fun x => !directedHamiltonian m x) (BitString q)) :
    m*m ≤ 64*q := by
  obtain ⟨k,hk,h⟩ := balanced hD hm
  have hle := h.rejecting hr
  simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hle
  exact hk.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle))

end Token

namespace DAGCut

section General

variable {σ : Signature} {G : Circuit σ n 1} {S : Finset (Fin n)}

theorem rejectingCover (K : DAGCut G S) {I : Interpretation σ Bool} {f : BooleanFunction n}
    (hc : G.Computes I (single f)) : RectangleCover S (fun x => !f x) (BitString K.bandwidth) := by
  let e : K.Message true × K.Message false ≃ BitString K.bandwidth :=
    Fintype.equivOfCardEq (by
      simp only [Message,BitString,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_coe,Fintype.card_fin]
      rw [bandwidth,pow_add])
  let label (x : BitString n) := e (K.sent I true x,K.sent I false x)
  refine ⟨fun k x => (!f x) = true ∧ label x = k,fun x => ⟨fun hx => ⟨_,hx,rfl⟩,
    fun ⟨_,hx,_⟩ => hx⟩,?_⟩
  rintro k x y ⟨_,hx⟩ ⟨hy,hy'⟩
  obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective (hx.trans hy'.symm))
  have ha : K.reply I true x (K.sent I false y) = K.sent I true y := by
    rw [← h2,← h1]
    exact K.reply_sent I x true
  have hb := K.reply_sent I y false
  obtain ⟨h₁,h₂,hout⟩ := K.crossing I x y _ _ ha hb
  have hyout := (K.crossing I y y _ _ (K.reply_sent I y true) hb).2.2
  have he : mix S y y = y := by funext i; simp [mix]
  rw [he] at hyout
  constructor
  · rw [hc,single_apply] at hout hyout
    rwa [hout,← hyout]
  · unfold label
    rw [h₁,h₂]
    exact hy'

end General

variable {σ : Signature} {C : Circuit σ (m*m) 1} {I : Interpretation σ Bool}

theorem expansion (K : DAGCut C D) (hm : 32 ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m))) :
    min (activeArcs D).card (activeArcs Dᶜ).card ≤ 31*K.bandwidth :=
  Token.rejecting_bits hm (K.rejectingCover hc)

theorem quadratic_bandwidth (K : DAGCut C D) (hD : Balanced D) (hm : 32 ≤ m)
    (hc : C.Computes I (single (directedHamiltonian m))) :
    m*m ≤ 64*K.bandwidth :=
  Token.balanced_rejecting_bits hD hm (K.rejectingCover hc)

end DAGCut
end QGCT.Quantum
