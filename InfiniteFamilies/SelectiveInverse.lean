import InfiniteFamilies.TailInverse
import InfiniteFamilies.DerivativePresentation

/-!
A selective inverse inside an ambient hereditary family. Each finite
prefix is grown only along admissible one-point extensions. Infinite
branching suffices for the ordinary derivative. Cofinite branching
also gives the strong derivative.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {G L K : Set (Set ℕ)} {strong : Prop}

private theorem selective_level (hS : S.Infinite) (hp : TracePresentation S L)
    (sub : L ⊆ G) (grow : ∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) ∧
      (strong → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G))
    (g : ℕ → ℕ) (n : ℕ) :
    let X := closure (maximalPatterns L)
    ∃ Y : Set Branch, IsClosed Y ∧
      (∃ M, ∀ b ∈ Y, ({i | b i = true} : Set ℕ).ncard ≤ M) ∧
      (∀ b ∈ Y, ∃ a ∈ X, ∀ i < n, b i = a i) ∧
      (∀ b ∈ Y, ({i | b i = true} : Set ℕ).Finite ∧
        ({i | b i = true} : Set ℕ).ncard ∈ S ∧
        ∀ m ≤ ({i | b i = true} : Set ℕ).ncard, ∃ a ∈ X, ∀ i < g m, b i = true → a i = true) ∧
      (∀ b ∈ Y, {i | b i = true} ∈ G) ∧
      ∀ A ∈ patternPrefixes X n, A ∈ appendDerivative^[n] (layerDown Y) ∧
        (strong → A ∈ strongDerivative^[n] (layerDown Y)) := by
  classical
  intro X
  obtain ⟨_, _, down, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  have old : X ⊆ {b : Branch | {i | b i = true} ∈ L} :=
    closure_minimal (fun _ h => h.1) closed
  have init (A) (ha : A ∈ patternPrefixes X n) : A ∈ G ∧ A ⊆ Set.Iio n := by
    obtain ⟨a, h, rfl⟩ := ha
    exact ⟨sub (down _ (old h) _ (fun _ hi => hi.2)), fun _ hi => hi.1⟩
  choose! Y cy bound valid app sd using fun A (ha : A ∈ patternPrefixes X n) =>
    exists_selective_layer hS grow g n (init A ha).1 (init A ha).2
  choose! M hM using bound
  let F := patternPrefixes X n
  refine ⟨⋃ A ∈ F, Y A, (patternPrefixes_finite X n).isClosed_biUnion cy,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := ((patternPrefixes_finite X n).image M).exists_le
    refine ⟨m, fun b hb => ?_⟩
    obtain ⟨A, ha, h⟩ := Set.mem_iUnion₂.mp hb
    exact (hM A ha b h).trans (hm _ (Set.mem_image_of_mem M ha))
  · intro b hb
    obtain ⟨A, ha, h⟩ := Set.mem_iUnion₂.mp hb
    have eq := (valid A ha b h).2.2.2.1
    obtain ⟨a, hx, rfl⟩ := ha
    exact ⟨a, hx, fun i hi => Bool.eq_iff_iff.mpr
      ((eq i hi).trans ⟨fun j => j.2, fun j => ⟨hi, j⟩⟩)⟩
  · intro b hb
    obtain ⟨A, ha, h⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨fin, _, size, _, keep⟩ := valid A ha b h
    obtain ⟨a, hx, rfl⟩ := ha
    exact ⟨fin, size, fun m hm => ⟨a, hx, fun i hi ht => (keep m hm i hi ht).2⟩⟩
  · intro b hb
    obtain ⟨A, ha, h⟩ := Set.mem_iUnion₂.mp hb
    exact (valid A ha b h).2.1
  · intro A ha
    have inc : Y A ⊆ ⋃ B ∈ F, Y B := fun _ h => Set.mem_iUnion₂.mpr ⟨A, ha, h⟩
    exact ⟨(monotone_appendDerivative.iterate n) (monotone_layerDown inc) (app A ha),
      fun hs => (monotone_strongDerivative.iterate n) (monotone_layerDown inc) (sd A ha hs)⟩

/-- An arbitrary permission family may be imposed in addition to every
finite size window. The resulting large-support limit is minimal. -/
theorem exists_selective_inverse (hS : S.Infinite) (hp : TracePresentation S L)
    (sub : L ⊆ G) (down : ∀ A ∈ G, ∀ B : Set ℕ, B ⊆ A → B ∈ G)
    (grow : ∀ A ∈ G, A.Finite → (∀ n : ℕ, ∃ i ≥ n, insert i A ∈ G) ∧
      (strong → ∃ n : ℕ, ∀ i ≥ n, insert i A ∈ G)) (g : ℕ → ℕ) :
    ∃ K, TracePresentation S K ∧ K ⊆ G ∧ WindowAgreement L K g ∧ cbOmega K = L ∧
      (strong → strongOmega K = L) ∧ largeLimits K = closure (maximalPatterns L) := by
  classical
  let X := closure (maximalPatterns L)
  choose Y cy bound close valid good high using selective_level hS hp sub grow g
  let K := layerDown (X ∪ ⋃ n, Y n)
  obtain ⟨hk, right, agree, lim⟩ := protected_layer_hull hS hp g Y cy bound close valid
  obtain ⟨_, fin, _, closed, _⟩ := (tracePresentation_iff _ _).mp hp
  have kdown := ((tracePresentation_iff _ _).mp hk).2.2.1
  have inside : K ⊆ G := by
    rintro A ⟨b, hb, h⟩
    refine down _ ?_ A h
    rcases hb with hx | hy
    · have old : X ⊆ {b : Branch | {i | b i = true} ∈ L} :=
        closure_minimal (fun _ ha => ha.1) closed
      exact sub (old hx)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact good n b hn
  have dec : Antitone (fun n => strongDerivative^[n] K) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [Function.iterate_succ_apply]
    refine (monotone_strongDerivative.iterate n) (show strongDerivative K ⊆ K from ?_)
    rintro A ⟨m, h⟩
    exact kdown _ (h m le_rfl).2 _ (Set.subset_insert m A)
  have lower (A) (ha : A ∈ L) (k : ℕ) :
      A ∈ appendDerivative^[k] K ∧ (strong → A ∈ strongDerivative^[k] K) := by
    obtain ⟨m, hm⟩ := (fin _ ha).exists_le
    obtain ⟨a, hmax, hA⟩ := exists_maximal_pattern closed ha
    let n := m + k + 1
    let B := {i | i < n ∧ a i = true}
    have le : k ≤ n := by unfold n; omega
    have ab : A ⊆ B := fun i hi => ⟨by unfold n; have := hm i hi; omega, hA hi⟩
    have inc : layerDown (Y n) ⊆ K :=
      monotone_layerDown (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨n, h⟩))
    obtain ⟨app, sd⟩ := high n B ⟨a, subset_closure hmax, rfl⟩
    exact ⟨appendDerivative_iterate_down kdown k B (appendDerivative_iterate_antitone kdown le
        ((monotone_appendDerivative.iterate n) inc app)) _ ab,
      fun hs => strong_iterate_down kdown k B
        (dec le ((monotone_strongDerivative.iterate n) inc (sd hs))) _ ab⟩
  have cb : cbOmega K = L :=
    Set.Subset.antisymm right fun A h => Set.mem_iInter.mpr fun k => (lower A h k).1
  exact ⟨K, hk, inside, agree, cb, fun hs =>
    Set.Subset.antisymm ((strongOmega_subset_cbOmega K).trans right)
      (fun A h => Set.mem_iInter.mpr fun k => (lower A h k).2 hs),
    Set.Subset.antisymm lim (closure_maximal_subset_largeLimits hk.univ (Or.inr (Or.inr cb)))⟩

end InfiniteFamilies
