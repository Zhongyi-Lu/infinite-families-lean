import InfiniteFamilies.Outside
import InfiniteFamilies.SpectrumLift
import InfiniteFamilies.SpectrumCore
import InfiniteFamilies.BlockStar

/-!
The full intersection spectrum and the exact external traces at a distinguished
point can be prescribed simultaneously. The smallest possible external trace
set for a hereditary family K is the closure of its maximal members.
-/

namespace InfiniteFamilies

open Topology

/-- The target is the first-bit cylinder. The enumeration covers *all* of F z. -/
def SpectrumModel (S : Set ℕ) (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ) : Prop :=
  IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧ spectrum F = S ∧
    z 0 = false ∧ F z = Set.range e

private theorem model_infinite {S : Set ℕ} {F : Branch → Set ℕ} {z : Branch}
    {e : ℕ ↪ ℕ} (h : SpectrumModel S F z e) : S.Infinite := by
  rw [← h.2.2.1]
  exact h.1.infinite_of_spectrum (fun x y hne => ⟨x, y, hne, h.1.finiteInter x y hne, rfl⟩)

private theorem firstCylinder_clopen : IsClopen {x : Branch | x 0 = false} :=
  (isClopen_discrete {false}).preimage (continuous_apply 0)

private theorem realize_outside_with_separation (S : Set ℕ) (X : Set Branch)
    (hS : S.Infinite) (hne : X.Nonempty) (hc : IsClosed X)
    (valid : ∀ b ∈ X,
      ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∃ F z e, SpectrumModel S F z e ∧ outsidePatterns F {x | x 0 = false} e = X ∧
      ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
  obtain ⟨f, _, hr, cont⟩ := PiNat.exists_retraction_of_isClosed
    (E := fun _ => Bool) hc hne
  let T (b : Branch) : Set ℕ := {i | f b i = true}
  have ht : ClopenTests T := fun i =>
    (isClopen_discrete {true}).preimage ((continuous_apply i).comp cont)
  have good (b : Branch) : (T b).Finite ∧ (T b).ncard ∈ S :=
    valid _ (hr ▸ Set.mem_range_self b)
  obtain ⟨C, a, z, hz, hC, hcen, htr, hfin, hp, hs⟩ :=
    exists_sized_core hS T ht (fun b => (good b).1) (fun b => (good b).2)
  obtain ⟨F, e, fam, emb, spec, he, tr, extra, _⟩ :=
    lift_sized_core hS T C a z hz hC hcen htr hfin hp hs
  refine ⟨F, z, e, ⟨fam, emb, spec, hz, he⟩, ?_, extra⟩
  have trace (y : Branch) (hy : y 0 ≠ false) :
      code (fun x => e ⁻¹' F x) y = f (fun j => y (j+1)) := by
    refine funext fun i => Bool.eq_iff_iff.mpr ?_
    rw [code_true_iff]
    exact tr y hy i
  rw [← hr]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, (trace y hy).symm⟩
  · rintro _ ⟨b, rfl⟩
    let y : Branch := fun j => Nat.casesOn j true b
    have hy : y 0 ≠ false := by change true ≠ false; decide
    exact ⟨y, hy, trace y hy⟩

/-- Exact outside patterns, before taking the hereditary closure. No zero
cardinality or empty pattern is required. -/
theorem outsidePatterns_iff (S : Set ℕ) (X : Set Branch) :
    (∃ F z e, SpectrumModel S F z e ∧ outsidePatterns F {x | x 0 = false} e = X) ↔
      S.Infinite ∧ X.Nonempty ∧ IsClosed X ∧ ∀ b ∈ X,
        ({i | b i = true} : Set ℕ).Finite ∧ ({i | b i = true} : Set ℕ).ncard ∈ S := by
  constructor
  · rintro ⟨F, z, e, hm, rfl⟩
    refine ⟨model_infinite hm, ⟨_, fun _ => true, ?_, rfl⟩,
      outsidePatterns_closed e hm.2.1.continuous firstCylinder_clopen.isOpen, ?_⟩
    · change true ≠ false
      decide
    intro b hb
    obtain ⟨hf, _, rfl, hz, he⟩ := hm
    obtain ⟨fin, y, hy, eq⟩ := outsidePatterns_intersection hf hz he hb
    have ne : z ≠ y := fun h => hy (h ▸ hz)
    exact ⟨fin, z, y, ne, hf.finiteInter z y ne, eq⟩
  · rintro ⟨hS, hne, hc, valid⟩
    obtain ⟨F, z, e, hm, hx, _⟩ := realize_outside_with_separation S X hS hne hc valid
    exact ⟨F, z, e, hm, hx⟩

/-- Preserve single-label separators off the center while realizing the
minimal compact family of traces. -/
theorem realize_minimal_outside_with_separation {S : Set ℕ} {K : Set (Set ℕ)}
    (hS : S.Infinite) (hp : TracePresentation S K) :
    ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = closure (maximalPatterns K) ∧
      ∀ x, x ≠ z → ∀ D : Finset ℕ, ∃ i ∈ F x, i ∉ D ∧ ∀ y, i ∈ F y → x 0 = y 0 := by
  obtain ⟨he, hf, hd, hc, hs⟩ := (tracePresentation_iff S K).mp hp
  have sub : closure (maximalPatterns K) ⊆ {b : Branch | {i | b i = true} ∈ K} :=
    closure_minimal (fun _ h => h.1) hc
  obtain ⟨b, hb, _⟩ := exists_maximal_pattern hc he
  obtain ⟨F, z, e, hm, hx, extra⟩ := realize_outside_with_separation S
    (closure (maximalPatterns K)) hS ⟨b, subset_closure hb⟩ isClosed_closure
    (fun c h => ⟨hf _ (sub h), hs c h⟩)
  refine ⟨F, z, e, hm, Set.ext fun s => ?_, hx, extra⟩
  rw [failedTests_iff_outside, hx]
  constructor
  · rintro ⟨c, h, hsub⟩
    exact hd _ (sub h) _ hsub
  · intro h
    obtain ⟨c, hm, hsub⟩ := exists_maximal_pattern hc h
    exact ⟨c, subset_closure hm, hsub⟩

/-- The minimal compact generator is realized exactly, with no extra traces. -/
theorem realize_minimal_outside {S : Set ℕ} {K : Set (Set ℕ)}
    (hS : S.Infinite) (hp : TracePresentation S K) :
    ∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K ∧
      outsidePatterns F {x | x 0 = false} e = closure (maximalPatterns K) := by
  obtain ⟨F, z, e, hm, hk, hx, _⟩ := realize_minimal_outside_with_separation hS hp
  exact ⟨F, z, e, hm, hk, hx⟩

theorem spectrumModel_iff_presentation (S : Set ℕ) (K : Set (Set ℕ)) :
    (∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K) ↔
    S.Infinite ∧ TracePresentation S K := by
  constructor
  · rintro ⟨F, z, e, hm, rfl⟩
    refine ⟨model_infinite hm, ?_⟩
    obtain ⟨hf, hc, rfl, hz, he⟩ := hm
    have hne : {x : Branch | x 0 = false} ≠ Set.univ := by
      intro h
      have : true = false := Set.eq_univ_iff_forall.mp h (fun _ => true)
      contradiction
    exact presentation_of_spectrum hf hc.continuous firstCylinder_clopen hz hne he
  · rintro ⟨hS, hK⟩
    obtain ⟨F, z, e, hm, hk, _⟩ := realize_minimal_outside hS hK
    exact ⟨F, z, e, hm, hk⟩

/-- Joint classification for every spectrum, including sparse spectra without zero. -/
theorem failed_tests_spectrum_iff (S : Set ℕ) (K : Set (Set ℕ)) :
    (∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = K) ↔
    S.Infinite ∧ ∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧
      (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ K} ∧ forcedSizes K ⊆ S := by
  rw [spectrumModel_iff_presentation, tracePresentation_iff_forcedSizes]

/-- For the infinite star the limiting singleton and petal size are the only
compulsory intersection sizes. -/
theorem blockStar_spectrum_iff {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    (∃ F z e, SpectrumModel S F z e ∧ FailedTests F {x | x 0 = false} e = blockStar d) ↔
    S.Infinite ∧ 1 ∈ S ∧ d ∈ S := by
  rw [spectrumModel_iff_presentation, blockStar_presentation_iff hd]

/-- At block length d, divisibility must persist under coordinatewise limits. -/
theorem block_failed_tests_iff {d : ℕ} (hd : 0 < d) (K : Set (Set ℕ)) :
    (∃ (F : Branch → Set ℕ) (z : Branch) (e : ℕ ↪ ℕ),
      IsFamily Set.univ F ∧ IsClosedEmbedding (code F) ∧
      spectrum F = Set.range (fun n : ℕ => d*n) ∧ z 0 = false ∧
      F z = Set.range e ∧ FailedTests F {x | x 0 = false} e = K) ↔
    (∅ ∈ K ∧ (∀ s ∈ K, s.Finite) ∧
      (∀ s ∈ K, ∀ t : Set ℕ, t ⊆ s → t ∈ K) ∧
      IsClosed {b : Branch | {i | b i = true} ∈ K} ∧
      ∀ b ∈ closure (maximalPatterns K), d ∣ ({i | b i = true} : Set ℕ).ncard) := by
  have hi : (Set.range (fun n : ℕ => d*n)).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
  have h := spectrumModel_iff_presentation (Set.range (fun n : ℕ => d*n)) K
  rw [and_iff_right hi, tracePresentation_iff] at h
  have mem (n : ℕ) : n ∈ Set.range (fun i : ℕ => d*i) ↔ d ∣ n :=
    ⟨fun ⟨i, he⟩ => ⟨i, he.symm⟩, fun ⟨i, he⟩ => ⟨i, he.symm⟩⟩
  simpa only [SpectrumModel, and_assoc, mem] using h

end InfiniteFamilies
