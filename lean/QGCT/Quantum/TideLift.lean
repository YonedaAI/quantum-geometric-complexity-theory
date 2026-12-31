module

public import QGCT.Quantum.TideReset

/-!
# Projection tests with a free companion for every late pivot
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t d l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p u v q : Fin m} {L S T : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {μ : Fin (m*m) → Fin (m*m)}
    {M : Fin (m*m) → Finset (Fin (m*m))} {U : Fin (m*m) → Finset (Fin m)}

open scoped Classical

/-- Any companion filling is allowed after the selected change of mode.
The pins and the initial complementary values are guaranteed at x. -/
def Mated (π : BitString (m*m) → Prop) (B : Finset (Fin m))
    (R : Marks F l) (L : Finset (Fin (m*m))) (μ : Fin (m*m) → Fin (m*m))
    (M : Fin (m*m) → Finset (Fin (m*m))) (v x : BitString (m*m)) :=
  π x ∧ (Fixed x v (internal B \ loops F) →
    ∃ T ⊆ L, (∀ j ∈ T, Fixed x v (M j) ∧ x (μ j) = !x j) ∧
      ∀ i ∈ eligible B, Fixed x v (R.flags i) →
        ∃ y, Varies x y T ∧
          ∀ U ⊆ eligible B, (∀ j ∈ U, Fixed x v (R.flags j)) →
            ∀ u, Varies y u (T.image μ ∪ U) → π u ∧ directedHamiltonian m u = u i)

variable {r : Fin m → Prop} {A : Device D X q ∅ S (agenda X E p r)}

lemma PairedDevice.project (a : PairedDevice A H W L M μ z)
    (h : carries A π W F y) (x : BitString (m*m))
    (hi : i ∈ arcInputs m) (he : i ∈ internal X) :
    ∃ u, Varies (packet A W F y none x) u S ∧
      ∀ U ⊆ internal X, ∀ w, Varies u w (S.image μ ∪ U) →
        π w ∧ directedHamiltonian m w = w i := by
  let s : modes X := some ⟨i,mem_inter.mpr ⟨hi,he⟩⟩
  refine ⟨packet A W F y s x,switch_packet _ _,?_⟩
  intro U hu w hw
  let T := S.image μ ∪ U
  have eq : packet A W F y s (mix T w x) = w := by
    funext j
    by_cases hj : j ∈ T
    · have ht : mix T w x j = w j := ite_eq_left hj
      rcases mem_union.mp hj with h|h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (a.pass hi s).trans ht
      exact (own_packet _ (hu h)).trans ht
    exact (input_packet _ (by simp [mix,hj])).trans (hw _ hj)
  have hz := h s (mix T w x)
  have hi' := own_packet (A:=A) (W:=W) (F:=F) (z:=y) (x:=mix T w x) s he
  rw [eq] at hz hi'
  exact ⟨hz.1,hz.2.trans hi'.symm⟩

theorem Lift.mated (h : Lift π B F k) (R : Marks F l)
    (hB : B ⊆ H) (hH : H.card ≤ t)
    (hs : ∀ i ∈ L, (vertices (alternatives μ M i)).card ≤ t)
    (hn : ∀ i ∈ L, i ∉ M i) (hf : ∀ i ∈ L, Disjoint (M i) (loops F))
    (ho : PairOffers L μ (fun i => vertices (alternatives μ M i)) H (size (spread d l t) t+t))
    (hi : Set.InjOn μ ↑L) (hd : Disjoint L (L.image μ))
    (hb : ∀ i ∈ L, μ i ≠ back i) (hg : ∀ i ∈ L, Disjoint (M i) (L.image μ))
    (hl : L ⊆ arcInputs m) (hμ : L.image μ ⊆ arcInputs m)
    (hk : size (spread d l t) t ≤ k) (hm : k+k ≤ m) (v : BitString (m*m)) :
    Lift (Mated π H R L μ M v) H (F \ R.pool) d := by
  intro E he hd' p hp r
  let X := R.region E H
  have heX : E ⊆ X := R.sub
  have hx : X.card ≤ spread d l t :=
    (R.card E H).trans (Nat.add_le_add he (Nat.mul_le_mul_right _ (Nat.add_le_add he hH)))
  obtain ⟨q,D,W,ht,hc,T,hT,A,hA⟩ := before_program (read:=agenda X E p r) hx (R.apart hd')
    hH (ho.ordinary le_rfl hH) (fun i e => hs i (mem_filter.mp e).1)
    (hk.trans (by omega)) v (fun _ a b => select_mode heX hp a b r)
  have a : PairedDevice A H W L M μ v := ⟨hA,hi,hd,hb,hg,hn,hl,hμ⟩
  obtain ⟨z,hz⟩ := h.carrier (hB.trans hA.common) hA.apart (hc.trans hk) (by omega) ht A none
  refine ⟨PairedDevice.prime T μ (packet A W F z none (R.neutral v)),?_⟩
  intro x hv
  obtain ⟨eq,hguard,ready⟩ := a.adjust hf R none heX hv
  have hz' := hz none x
  refine ⟨⟨(congrArg π eq).mp hz'.1,?_⟩,
    (congrArg (directedHamiltonian m) eq.symm).trans hz'.2⟩
  intro hx
  refine ⟨T,a.sub,fun _ hi => ⟨hguard hx _ hi,a.preset R none heX hv _ hi⟩,?_⟩
  intro i hi hi'
  obtain ⟨y,hxy,hu⟩ := a.project hz x (eligible_sub _ hi) (ready _ hi hi')
  refine ⟨y,fun j hj => (congrFun eq.symm j).trans (hxy j hj),?_⟩
  exact fun U hs he => hu U (fun _ h => ready _ (hs h) (he _ h))

end QGCT.Quantum.Residual.Tower
