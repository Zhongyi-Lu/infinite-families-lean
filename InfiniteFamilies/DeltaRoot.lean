import InfiniteFamilies.Maximal

/-! Finite coordinate agreement and roots of countable Δ-systems of maximal patterns. -/

namespace InfiniteFamilies

open Filter Topology

/-- A branch is in the closure precisely when every finite window can be matched. -/
theorem closure_iff_finite_agreement {A : Set Branch} {b : Branch} :
    b ∈ closure A ↔ ∀ D : Set ℕ, D.Finite → ∃ a ∈ A, ∀ i ∈ D, a i = b i := by
  constructor
  · intro h D hd
    let V (i : ℕ) : Set Branch := (fun x : Branch => x i) ⁻¹' {b i}
    have op : IsOpen (⋂ i ∈ D, V i) := hd.isOpen_biInter fun i _ =>
      (isClopen_discrete {b i}).isOpen.preimage (continuous_apply i)
    obtain ⟨a, ha, haA⟩ := mem_closure_iff.mp h _ op (Set.mem_iInter₂.mpr fun _ _ => rfl)
    exact ⟨a, haA, Set.mem_iInter₂.mp ha⟩
  · intro h
    choose f hf agree using fun n => h (Set.Iic n) (Set.finite_Iic_nat n)
    have lim : Tendsto f atTop (𝓝 b) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
      exact (eventually_ge_atTop i).mono fun n hn => (agree n i hn).symm
    exact mem_closure_of_tendsto lim (Eventually.of_forall hf)

/-- A countable Δ-system converges to its root in the product topology.
Every coordinate outside the root occurs in at most one term. -/
theorem tendsto_delta_root {b : Branch} {f : ℕ → Branch}
    (h : ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | b i = true}) :
    Tendsto f atTop (𝓝 b) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
  have common (m n : ℕ) (hne : m ≠ n) :
      f m i = true ∧ f n i = true ↔ b i = true :=
    Set.ext_iff.mp (h m n hne) i
  by_cases hi : b i = true
  · exact Eventually.of_forall fun n =>
      hi.trans ((common n (n+1) (Nat.ne_of_lt (Nat.lt_succ_self n))).mpr hi).1.symm
  by_cases hex : ∃ m, f m i = true
  · obtain ⟨m, hm⟩ := hex
    filter_upwards [eventually_gt_atTop m] with n hn
    exact Bool.eq_iff_iff.mpr ⟨fun hb => (hi hb).elim, fun hni =>
      (hi ((common m n hn.ne).mp ⟨hm, hni⟩)).elim⟩
  · exact Eventually.of_forall fun n =>
      Bool.eq_iff_iff.mpr ⟨fun hb => (hi hb).elim, fun hni => (hex ⟨n, hni⟩).elim⟩

/-- Select a new pattern agreeing with the root on its support and on the
union of all previously selected supports. This makes the petals disjoint. -/
theorem delta_root_of_mem_closure {A : Set Branch} {b : Branch}
    (hfin : ∀ a ∈ A, ({i | a i = true} : Set ℕ).Finite)
    (hb : ({i | b i = true} : Set ℕ).Finite) (h : b ∈ closure A) (hne : b ∉ A) :
    ∃ f : ℕ → Branch, Function.Injective f ∧ (∀ n, f n ∈ A) ∧
      ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | b i = true} := by
  let supp (a : Branch) : Set ℕ := {i | a i = true}
  let P (a : Branch) := a ∈ A ∧ supp b ⊆ supp a
  let R (a c : Branch) := supp a ∩ supp c = supp b
  have : Std.Symm R := ⟨fun a c he => (Set.inter_comm (supp c) (supp a)).trans he⟩
  have step (s : Finset Branch) (hs : ∀ a ∈ s, P a) : ∃ c, P c ∧ ∀ a ∈ s, R a c := by
    let D := supp b ∪ ⋃ a ∈ (s : Set Branch), supp a
    have hd : D.Finite := hb.union (s.finite_toSet.biUnion fun a ha => hfin a (hs a ha).1)
    obtain ⟨c, hc, agree⟩ := closure_iff_finite_agreement.mp h D hd
    have sub : supp b ⊆ supp c := fun i hi => (agree i (Or.inl hi)).trans hi
    refine ⟨c, ⟨hc, sub⟩, fun a ha => Set.Subset.antisymm ?_ (Set.subset_inter (hs a ha).2 sub)⟩
    intro i hi
    have hiD : i ∈ D := Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, hi.1⟩)
    exact (agree i hiD).symm.trans hi.2
  obtain ⟨f, hf, pairs⟩ := exists_seq_of_forall_finset_exists' P R step
  refine ⟨f, ?_, fun n => (hf n).1, fun _ _ hmn => pairs hmn⟩
  intro m n he
  by_contra hmn
  have eq : supp (f m) ∩ supp (f n) = supp b := pairs hmn
  rw [he, Set.inter_self] at eq
  have hnb : f n = b := funext fun i => Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq i)
  exact hne (hnb ▸ (hf n).1)

/-- For a closed family of finite sets, the extra limit patterns of its
maximal members are exactly roots of infinite Δ-systems of such members. -/
theorem maximal_closure_iff_delta_root {K : Set (Set ℕ)}
    (hf : ∀ s ∈ K, s.Finite) (hc : IsClosed {a : Branch | {i | a i = true} ∈ K})
    (b : Branch) :
    b ∈ closure (maximalPatterns K) ↔ b ∈ maximalPatterns K ∨
      ∃ f : ℕ → Branch, Function.Injective f ∧ (∀ n, f n ∈ maximalPatterns K) ∧
        ∀ m n, m ≠ n → {i | f m i = true} ∩ {i | f n i = true} = {i | b i = true} := by
  constructor
  · intro h
    by_cases hb : b ∈ maximalPatterns K
    · exact Or.inl hb
    have sub : closure (maximalPatterns K) ⊆ {a : Branch | {i | a i = true} ∈ K} :=
      closure_minimal (fun _ ha => ha.1) hc
    exact Or.inr (delta_root_of_mem_closure (fun _ ha => hf _ ha.1) (hf _ (sub h)) h hb)
  · rintro (hb | ⟨f, _, hf', hpair⟩)
    · exact subset_closure hb
    · exact mem_closure_of_tendsto (tendsto_delta_root hpair) (Eventually.of_forall hf')

end InfiniteFamilies
