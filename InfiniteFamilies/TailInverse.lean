import InfiniteFamilies.TailSpace
import InfiniteFamilies.TailDerivative
import InfiniteFamilies.GlobalBudget
import InfiniteFamilies.LargeLimits
import InfiniteFamilies.SelectiveLayer

/-!
A simultaneous inverse at the first limit for the three derivatives.
A separate finite window may be protected at every cardinality, with
no growth or regularity condition on these windows.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L : Set (Set ℕ)}

/-- Membership at height k gives a genuine k-point extension. -/
theorem exists_extension_of_append_iterate (hp : TracePresentation Set.univ K)
    (k : ℕ) {A : Set ℕ} (h : A ∈ appendDerivative^[k] K) :
    ∃ B ∈ K, A ⊆ B ∧ A.ncard + k ≤ B.ncard := by
  induction k generalizing A with
  | zero => exact ⟨A, h, Set.Subset.rfl, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨i, _, hi, h'⟩ := h 0
    obtain ⟨B, hb, sub, le⟩ := ih h'
    have sub' := (Set.subset_insert i A).trans sub
    have fin := (((tracePresentation_iff _ _).mp hp).2.1 _ hb).subset sub'
    rw [Set.ncard_insert_of_notMem hi fin] at le
    exact ⟨B, hb, sub', by omega⟩

/-- K agrees with L on all m-element tests inside the prescribed mth window. -/
def WindowAgreement (L K : Set (Set ℕ)) (g : ℕ → ℕ) : Prop :=
  ∀ t : Finset ℕ, (∀ i ∈ t, i < g t.card) → ((t : Set ℕ) ∈ K ↔ (t : Set ℕ) ∈ L)

/-- Glue closed layers with bounded supports. Only points in the original
closed family can occur as limits of arbitrarily large maximal supports. -/
theorem protected_layer_hull (hS : S.Infinite) (hp : TracePresentation S L)
    (g : ℕ → ℕ) (Y : ℕ → Set Branch)
    (cy : ∀ n, IsClosed (Y n))
    (bounded : ∀ n, ∃ M, ∀ b ∈ Y n, ({i | b i = true} : Set ℕ).ncard ≤ M)
    (close : ∀ n, ∀ b ∈ Y n, ∃ a ∈ closure (maximalPatterns L), ∀ i < n, b i = a i)
    (valid : ∀ n, ∀ b ∈ Y n, ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S ∧
      ∀ m ≤ ({i | b i = true} : Set ℕ).ncard, ∃ a ∈ closure (maximalPatterns L),
        ∀ i < g m, b i = true → a i = true) :
    let K := layerDown (closure (maximalPatterns L) ∪ ⋃ n, Y n)
    TracePresentation S K ∧ cbOmega K ⊆ L ∧ WindowAgreement L K g ∧
      largeLimits K ⊆ closure (maximalPatterns L) := by
  classical
  obtain ⟨empty, fin, down, closed, size⟩ := (tracePresentation_iff S L).mp hp
  let X := closure (maximalPatterns L)
  have sub : X ⊆ {b : Branch | {i | b i = true} ∈ L} :=
    closure_minimal (fun _ h => h.1) closed
  obtain ⟨p, hp', _⟩ := exists_maximal_pattern closed empty
  choose M bound using bounded
  let Z := X ∪ ⋃ n, Y n
  have cz : IsClosed Z := closed_approaching_layers isClosed_closure Y cy close
  have good : ∀ b ∈ Z, ({i | b i = true} : Set ℕ).Finite ∧
      ({i | b i = true} : Set ℕ).ncard ∈ S := by
    rintro b (h | h)
    · exact ⟨fin _ (sub h), size b h⟩
    obtain ⟨n, h⟩ := Set.mem_iUnion.mp h
    exact ⟨(valid n b h).1, (valid n b h).2.1⟩
  obtain ⟨F, z, e, hm, hx⟩ := (outsidePatterns_iff S Z).mpr
    ⟨hS, ⟨p, Or.inl (subset_closure hp')⟩, cz, good⟩
  let K := FailedTests F {x | x 0 = false} e
  have hk : TracePresentation S K :=
    ((spectrumModel_iff_presentation S K).mp ⟨F, z, e, hm, rfl⟩).2
  have mem (s : Set ℕ) : s ∈ K ↔ ∃ b ∈ Z, s ⊆ {i | b i = true} := by
    unfold K
    rw [failedTests_iff_outside, hx]
  have right : cbOmega K ⊆ L := by
    intro A ha
    have hA : A ∈ K := Set.mem_iInter.mp ha 0
    obtain ⟨m, hm⟩ := (((tracePresentation_iff _ _).mp hk).2.1 _ hA).exists_le
    obtain ⟨q, hq⟩ := ((Set.finite_Iic m).image M).exists_le
    obtain ⟨B, hB, ab, large⟩ :=
      exists_extension_of_append_iterate hk.univ (q + 1) (Set.mem_iInter.mp ha _)
    obtain ⟨b, hb, hsub⟩ := (mem B).mp hB
    rcases hb with hx | hy
    · exact down _ (sub hx) A (ab.trans hsub)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have lt : m < n := by
      by_contra! le
      have j := ((Set.ncard_le_ncard hsub (valid n b hn).1).trans
        (bound n b hn)).trans (hq _ (Set.mem_image_of_mem M (show n ∈ Set.Iic m from le)))
      omega
    obtain ⟨a, ha', eq⟩ := close n b hn
    apply down _ (sub ha') A
    intro i hi
    exact (eq i ((hm i hi).trans_lt lt)).symm.trans (hsub (ab hi))
  have eq : layerDown Z = K := Set.ext fun s => (mem s).symm
  change TracePresentation S (layerDown Z) ∧ _
  rw [eq]
  have inside : L ⊆ K := by
    intro A ha
    obtain ⟨a, hmax, hA⟩ := exists_maximal_pattern closed ha
    exact (mem A).mpr ⟨a, Or.inl (subset_closure hmax), hA⟩
  refine ⟨hk, right, ?_, largeLimits_subset_of_layers isClosed_closure mem
    (fun n => ⟨M n, bound n⟩) close⟩
  intro t small
  refine ⟨fun ht => ?_, fun ht => inside ht⟩
  obtain ⟨b, hb, hsub⟩ := (mem _).mp ht
  rcases hb with hx | hy
  · exact down _ (sub hx) _ hsub
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  have le := Set.ncard_le_ncard hsub (valid n b hn).1
  rw [Set.ncard_coe_finset] at le
  obtain ⟨a, ha, keep⟩ := (valid n b hn).2.2 t.card le
  exact down _ (sub ha) _ fun i hi => keep i (small i hi) (hsub hi)

/-- The three possible extension requirements can all be prescribed at
once, retaining a given spectrum and every chosen finite size window. -/
theorem exists_protected_inverse_exact (hS : S.Infinite) (hp : TracePresentation S L) (g : ℕ → ℕ) :
    ∃ K, TracePresentation S K ∧ tailLinks K = L ∧ strongOmega K = L ∧
      cbOmega K = L ∧ WindowAgreement L K g ∧ largeLimits K = closure (maximalPatterns L) := by
  classical
  obtain ⟨_, fin, _, closed, _⟩ := (tracePresentation_iff S L).mp hp
  let X := closure (maximalPatterns L)
  choose Y cy bounded close valid extend using exists_protected_layer hS X g
  let K := layerDown (X ∪ ⋃ n, Y n)
  obtain ⟨hk, right, hw, lim⟩ := protected_layer_hull hS hp g Y cy bounded close valid
  have mem (s : Set ℕ) : s ∈ K ↔ ∃ b ∈ X ∪ ⋃ n, Y n, s ⊆ {i | b i = true} := Iff.rfl
  have left : L ⊆ tailLinks K := by
    intro A ha k
    obtain ⟨m, hm⟩ := (fin _ ha).exists_le
    obtain ⟨a, hmax, hA⟩ := exists_maximal_pattern closed ha
    obtain ⟨d, hd⟩ := extend (m + k + 1) a (subset_closure hmax)
    refine ⟨d, fun t ht late => ?_⟩
    obtain ⟨b, hb, ht'⟩ := hd t (by omega) late
    apply (mem _).mpr
    refine ⟨b, Or.inr (Set.mem_iUnion.mpr ⟨_, hb⟩), Set.Subset.trans ?_ ht'⟩
    exact Set.union_subset_union (fun i hi => ⟨by have := hm i hi; omega, hA hi⟩) Set.Subset.rfl
  have ts := tailLinks_subset_strongOmega hk.univ
  have sc := strongOmega_subset_cbOmega K
  have eq : tailLinks K = L := Set.Subset.antisymm (ts.trans (sc.trans right)) left
  exact ⟨K, hk, eq, Set.Subset.antisymm (sc.trans right) (left.trans ts),
    Set.Subset.antisymm right (left.trans (ts.trans sc)), hw,
    Set.Subset.antisymm lim (closure_maximal_subset_largeLimits hk.univ (Or.inl eq))⟩

/-- The simultaneous inverse, forgetting the precise large-support limits. -/
theorem exists_protected_inverse (hS : S.Infinite) (hp : TracePresentation S L) (g : ℕ → ℕ) :
    ∃ K, TracePresentation S K ∧ tailLinks K = L ∧ strongOmega K = L ∧
      cbOmega K = L ∧ WindowAgreement L K g := by
  obtain ⟨K, hk, ht, hs, hc, hw, _⟩ := exists_protected_inverse_exact hS hp g
  exact ⟨K, hk, ht, hs, hc, hw⟩

end InfiniteFamilies
