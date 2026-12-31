import InfiniteFamilies.Embedding
import InfiniteFamilies.Levels

/-!
A closed hereditary family is the image of a continuous selector that accepts
true bits until a prefix fails its membership test. In the opposite direction,
the tests shared with at least one point outside a clopen set form a closed family.
-/

namespace InfiniteFamilies

open Filter Topology

private theorem mem_of_initial_segments {K : Set (Set ℕ)}
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) {a : Set ℕ}
    (h : ∀ n : ℕ, {i | i < n ∧ i ∈ a} ∈ K) : a ∈ K := by
  let f : ℕ → Branch := fun n i => if i < n then a.boolIndicator i else false
  have hlim : Tendsto f atTop (𝓝 a.boolIndicator) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n hn =>
      (ite_eq_left hn).symm)
  have hmem (n : ℕ) : {i | f n i = true} ∈ K := by
    have heq : {i | f n i = true} = {i | i < n ∧ i ∈ a} := by
      ext i
      by_cases hi : i < n <;> simp [f, hi, a.mem_iff_boolIndicator]
    exact heq.symm ▸ h n
  have ha : {i | a.boolIndicator i = true} ∈ K :=
    hc.mem_of_tendsto hlim (Eventually.of_forall hmem)
  rwa [show {i | a.boolIndicator i = true} = a from a.preimage_boolIndicator_true] at ha

/-- Parametrize a closed hereditary family by a selector with clopen coordinate tests. -/
theorem parametrize_hereditary {K : Set (Set ℕ)} (he : ∅ ∈ K)
    (hdown : ∀ a ∈ K, ∀ b : Set ℕ, b ⊆ a → b ∈ K)
    (hc : IsClosed {b : Branch | {i | b i = true} ∈ K}) :
    ∃ T : Branch → Set ℕ, (∀ i, IsClopen {b | i ∈ T b}) ∧ Set.range T = K := by
  let initial (b : Branch) (n : ℕ) : Set ℕ := {i | i < n ∧ b i = true}
  let T (b : Branch) : Set ℕ := {i | b i = true ∧ initial b (i + 1) ∈ K}
  refine ⟨T, fun i => ?_, Set.Subset.antisymm ?_ ?_⟩
  · let U : Set Branch := {b | i ∈ T b}
    have heq : U = levelWord (i + 1) ⁻¹' (levelWord (i + 1) '' U) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro b ⟨c, hc', he'⟩
      have agree := levelWord_eq_iff.mp he'
      have hi : initial c (i + 1) = initial b (i + 1) :=
        Set.ext fun j => and_congr_right fun h => by rw [agree j h]
      exact ⟨(agree i (Nat.lt_succ_self i)).symm.trans hc'.1, hi ▸ hc'.2⟩
    change IsClopen U
    rw [heq]
    exact (isClopen_discrete _).preimage (continuous_levelWord _)
  · rintro _ ⟨b, rfl⟩
    apply mem_of_initial_segments hc
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      by_cases hn : n ∈ T b
      · exact hdown _ hn.2 _ fun _ hi => ⟨hi.1, hi.2.1⟩
      · apply hdown _ ih
        rintro i ⟨hi, hit⟩
        exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h => hn (h ▸ hit)), hit⟩
  · intro a ha
    refine ⟨a.boolIndicator, Set.ext fun i => ⟨fun hi => (a.mem_iff_boolIndicator i).mpr hi.1,
      fun hi => ?_⟩⟩
    exact ⟨(a.mem_iff_boolIndicator i).mp hi,
      hdown _ ha _ fun j hj => (a.mem_iff_boolIndicator j).mpr hj.2⟩

/-- Project the closed incidence relation from the compact space of pairs of branches. -/
theorem closed_bad_tests {F : Branch → Set ℕ} {U : Set Branch}
    (hc : Continuous (code F)) (hu : IsClopen U) (x : Branch) :
    IsClosed {b : Branch | ∃ y ∉ U, {i | b i = true} ⊆ F x ∩ F y} := by
  let E (i : ℕ) : Set (Branch × Branch) := {p | p.1 i = true → i ∈ F x ∩ F p.2}
  have closed (i : ℕ) : IsClosed (E i) := by
    let R : Set (Bool × Bool) := {v | v.1 = true → i ∈ F x ∧ v.2 = true}
    have eq : E i = (fun p : Branch × Branch => (p.1 i, code F p.2 i)) ⁻¹' R := by
      ext p
      exact imp_congr_right fun _ => and_congr_right fun _ => (code_true_iff F p.2 i).symm
    rw [eq]
    exact (isClopen_discrete R).isClosed.preimage
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp (hc.comp continuous_snd)))
  let S : Set (Branch × Branch) := (Prod.snd ⁻¹' Uᶜ) ∩ ⋂ i, E i
  have hS : IsClosed S :=
    (hu.isOpen.isClosed_compl.preimage continuous_snd).inter (isClosed_iInter closed)
  have heq : {b : Branch | ∃ y ∉ U, {i | b i = true} ⊆ F x ∩ F y} = Prod.fst '' S := by
    apply Set.Subset.antisymm
    · rintro b ⟨y, hy, h⟩
      exact ⟨(b, y), ⟨hy, Set.mem_iInter.mpr fun _ hi => h hi⟩, rfl⟩
    · rintro _ ⟨⟨b, y⟩, ⟨hy, h⟩, rfl⟩
      exact ⟨y, hy, fun i hi => Set.mem_iInter.mp h i hi⟩
  rw [heq]
  exact (hS.isCompact.image continuous_fst).isClosed

end InfiniteFamilies
