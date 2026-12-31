module

public import QGCT.Masking.QueryVectorReader

/-!
# A common copy-preserving intertwiner for all local functions of selected sites
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix
open scoped PowerSeries.WithPiTopology

variable {I : Type*} {c : ℕ} {F G : BitString n → BitString j}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

/-- Support concerns sites. Their labels, and the information extracted
from all the output bits at each site, are unrestricted. -/
def Reader.Supports (R : Reader I n j c) (S : Finset (BitString n))
    (test : (I → Bool) → Bool) :=
  ∀ x y, (∀ i, R.site i ∈ S → x i = y i) → test x = test y

theorem Synchronous.transport (hh : Synchronous k F G) (R : Reader I n j c)
    (S : Finset (BitString n)) (hs : #S≤k) :
    ∃ U : GL ((Gal(Extension K p l / K) ⧸ H) → Fin c → BitString n) ℂ, PreservesCopy U.val ∧
      ∀ test, R.Supports S test → ∀ a,
        U * s.induce (probeParameter h (test ∘ R.row F)) a * U⁻¹ =
          s.induce (probeParameter h (test ∘ R.row G)) a := by
  obtain ⟨e,he⟩ := hh.reader R S hs
  exact ⟨_,tensor_permutation_preservesCopy _ e,
    fun _ ht _ => induced_probe_transport h s e (fun a => ht _ _ (he a)) _⟩

theorem Synchronous.euler (hh : Synchronous k F G) (R : Reader I n j c)
    (S : Finset (BitString n)) (hs : #S≤k) {test : (I → Bool) → Bool}
    (ht : R.Supports S test) :
    let f := test ∘ R.row F
    let g := test ∘ R.row G
    (∀ P : Place K, probeFactor h s f P = probeFactor h u g P) ∧
      (∏' P : Place K, (probeFactor h s f P)⁻¹) = (∏' P : Place K, (probeFactor h u g P)⁻¹) := by
  obtain ⟨U,_,hU⟩ := hh.transport h s R S hs
  intro f g
  have he : probeL h s f = probeL h u g := by
    apply ((probeL_eq_iff_conjugate h s s f g).mpr ⟨U,hU test ht⟩).trans
    exact (probeL_eq_iff_count ..).mpr rfl
  exact ⟨(probeL_eq_iff_local ..).mp he,by rwa [probe_euler_product,probe_euler_product]⟩

def Reader.restricted (R : Reader I n j c) (S : Finset (BitString n))
    (F : BitString n → BitString j) (a : Fin c → BitString n) (i : {i // R.site i ∈ S}) :=
  R.row F a i.val

theorem Synchronous.markings (hh : Synchronous k F G) (R : Reader I n j c)
    (S : Finset (BitString n)) (hs : #S≤k) :
    let f := R.restricted S F
    let g := R.restricted S G
    CopyConjugate (projectors ℂ f) (projectors ℂ g) ∧
      ∀ d, BoundedCycleAgreement d (projectors ℂ f) (projectors ℂ g) ∧
        WireAgreement h s u f g d ∧ WireTransport h s f g d := by
  obtain ⟨e,he⟩ := hh.reader R S hs
  intro f g
  have hc (a) : f a = g (e a) := funext fun i => he a _ i.property
  have ha (t : CosetSection H) (d) : WireAgreement h s t f g d :=
    (wireAgreement_iff_markedMatch ..).mpr fun _ _ => ⟨e,fun a i _ => congrFun (hc a) i⟩
  exact ⟨(copyConjugate_projectors_iff ..).mpr ⟨e,hc⟩,fun d =>
    ⟨(wireAgreement_iff_boundedCycle ..).mp (ha u d),ha u d,
      (wireAgreement_iff_transport ..).mp (ha s d)⟩⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
