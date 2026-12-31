module

public import QGCT.Cycles.SatAnchorPlace

/-!
# A product decomposition of all changed verifier rows
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

abbrev Triple (k : ℕ) := BitString k × Pair k k

variable {k : ℕ}

def encoded (u : Triple k) : Pair (width k) (width k) :=
  (bits (pack (List.ofFn u.2.1) (List.ofFn u.1))
    (by rw [shape _ _ (by simp),List.length_ofFn]),
    bits (carry k (List.ofFn u.2.2)) (carry_length _ _ List.length_ofFn))

theorem encoded_fst (u : Triple k) :
    List.ofFn (encoded u).1 = pack (List.ofFn u.2.1) (List.ofFn u.1) :=
  bits_word _ (by rw [shape _ _ (by simp),List.length_ofFn])

theorem encoded_snd (u : Triple k) :
    List.ofFn (encoded u).2 = carry k (List.ofFn u.2.2) :=
  bits_word _ (carry_length _ _ List.length_ofFn)

theorem encoded_control (u : Triple k) (i : Fin k) :
    (encoded u).1 (controlSite i) = u.1 i := by
  apply Option.some.inj
  rw [← bit_at,encoded_fst,packed_control _ _ List.length_ofFn,bit_at]

theorem encoded_data (u : Triple k) (i : Fin k) :
    (encoded u).1 (dataSite i) = u.2.1 i := by
  apply Option.some.inj
  rw [← bit_at,encoded_fst,packed_data _ _ List.length_ofFn List.length_ofFn,bit_at]

theorem encoded_witness (u : Triple k) (i : Fin k) :
    (encoded u).2 (witnessSite i) = u.2.2 i := by
  apply Option.some.inj
  rw [← bit_at,encoded_snd,carried_at _ List.length_ofFn,bit_at]

theorem encoded_injective : Function.Injective (@encoded k) := by
  intro u v he
  apply Prod.ext
  · funext i
    rw [← encoded_control,← encoded_control v,he]
  apply Prod.ext
  · funext i
    rw [← encoded_data,← encoded_data v,he]
  funext i
  rw [← encoded_witness,← encoded_witness v,he]

theorem encoded_event (B : Description) (u : Triple k) :
    event B (List.ofFn (encoded u).1) (List.ofFn (encoded u).2) = rows B k u.2.1 u.2.2 := by
  rw [encoded_fst,encoded_snd]
  simp only [event,data_pack,control_pack,List.length_ofFn,
    extract_carry _ (List.ofFn u.2.2) List.length_ofFn,beq_self_eq_true,Bool.true_and]
  rfl

theorem encoded_sat (u : Triple k) :
    rows sat (width k) (encoded u).1 (encoded u).2 = parityBit (List.ofFn u.1) := by
  rw [rows,encoded_fst,encoded_snd,carry]
  simpa only [List.length_ofFn] using striped (List.ofFn u.2.1) (List.ofFn u.1)
    (List.ofFn u.2.2 ++ List.replicate (74+56*k) true)

def events (B : Description) (n : ℕ) :=
  univ.filter fun u : Pair n n => event B (List.ofFn u.1) (List.ofFn u.2) = true

def positives (B : Description) (k : ℕ) :=
  univ.filter fun p : Pair k k => rows B k p.1 p.2 = true

theorem in_events (B : Description) (u : Triple k) :
    encoded u ∈ events B (width k) ↔ u.2 ∈ positives B k := by
  simp only [events,positives,mem_filter,mem_univ,encoded_event]

theorem events_image (B : Description) (k : ℕ) :
    events B (width k) = (univ ×ˢ positives B k).image encoded := by
  ext u
  constructor
  · intro hu
    obtain ⟨y,z,v,hx,hz,hv,hw,_⟩ := (event_iff ..).mp (mem_filter.mp hu).2
    have hy : y.length = k := by
      have h := congrArg List.length hx
      rw [List.length_ofFn,shape _ _ hz] at h
      unfold width at h
      omega
    let p : Triple k := (bits z (hz.trans hy),bits y hy,bits v (hv.trans hy))
    have he : encoded p = u := by
      apply Prod.ext
      · apply List.ofFn_injective
        rw [encoded_fst,hx]
        simp only [p,bits_word]
      apply List.ofFn_injective
      rw [encoded_snd,hw,hy]
      simp only [p,bits_word]
    exact mem_image.mpr ⟨p,mem_product.mpr ⟨mem_univ _,
      (in_events B p).mp (he.symm ▸ hu)⟩,he⟩
  intro hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (in_events B p).mpr (mem_product.mp hp).2

theorem events_card (B : Description) (k : ℕ) :
    (events B (width k)).card = 2^k * (positives B k).card := by
  rw [events_image,card_image_of_injective _ encoded_injective,card_product]
  simp [BitString]

end Anchor

end PrefixGeometry

end QGCT.Cycles
