import InfiniteFamilies.ContinuousPad
import InfiniteFamilies.InterpolationLimits
import InfiniteFamilies.StrongBudgetPool

/-!
A change of spectrum by adding faces of bounded size. The closure at
one fixed threshold controls this problem. The intersection of those
closures alone suffices when no size bound on new faces is imposed.
-/

namespace InfiniteFamilies
open scoped Classical

private theorem spectrum_extension_with_sizes {K : Set (Set ℕ)} {S R : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hR : R.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d limit : ℕ}
    (fits : Nat.nth (· ∈ R) d ≤ max d limit)
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S)
    (allowed : ∀ b ∈ closure {b ∈ maximalPatterns K | ({i | b i = true} : Set ℕ).ncard ≤ d},
      Nat.nth (· ∈ R) ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∀ n : ℕ, ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ limit) ∧
      ∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K := by
  intro n
  obtain ⟨empty,fin,down,cl,_⟩ := (tracePresentation_iff _ _).mp hp
  -- The two closures may overlap. Their union still covers every generator.
  let C := closure (largeMaximalPatterns K (d+1))
  let B := closure {b ∈ maximalPatterns K | ({i | b i = true} : Set ℕ).ncard ≤ d}
  have orig : closure (maximalPatterns K) ⊆ supportSpace K :=
    closure_minimal (fun _ h => h.1) cl
  have old : C ⊆ supportSpace K := by
    apply Set.Subset.trans _ orig
    exact closure_mono (fun _ h => h.1)
  have small : B ⊆ supportSpace K := by
    apply Set.Subset.trans _ orig
    exact closure_mono (fun _ h => h.1)
  have bounded (b) (hb : b ∈ B) : ({i | b i = true} : Set ℕ).ncard ≤ d := by
    obtain ⟨c,⟨hc,sz⟩,eq⟩ := closure_iff_finite_agreement.mp hb _ (fin _ (small hb))
    have sub : {i | b i = true} ⊆ {i | c i = true} :=
      fun i hi => (eq i hi).trans hi
    exact (Set.ncard_le_ncard sub (fin _ hc.1)).trans sz
  obtain ⟨P,g,pool,keep⟩ := exists_strong_budget_pool hp cost
  let M := Nat.nth (· ∈ R) d
  -- A single cutoff protects every relevant finite window.
  let N := max n ((Finset.range (M+1)).sup g)
  obtain ⟨U,cont,inc,add,rank⟩ := exists_continuous_pad_exact hR pool N
  have good (b) (hb : b ∈ B) : (U b).Finite ∧ (U b).ncard ∈ S ∧ (U b).ncard ≤ M := by
    obtain ⟨f,e⟩ := rank b (fin _ (small hb))
    refine ⟨f,?_⟩
    rw [e]
    exact ⟨allowed b hb,
      (Nat.nth_strictMono (p := (· ∈ R)) hR).monotone (bounded b hb)⟩
  let Y := C ∪ code U '' B
  let H := layerDown Y
  have base : K ⊆ H := by
    intro s hs
    obtain ⟨b,hb,sub⟩ := exists_maximal_pattern cl hs
    by_cases h : ({i | b i = true} : Set ℕ).ncard ≤ d
    · exact ⟨code U b,Or.inr ⟨b,subset_closure ⟨hb,h⟩,rfl⟩,
        fun i hi => (code_true_iff U b i).mpr (inc b (sub hi))⟩
    exact ⟨b,Or.inl (subset_closure ⟨hb,Nat.lt_of_not_ge h⟩),sub⟩
  have pres : TracePresentation S H := by
    obtain ⟨b,hb,_⟩ := base empty
    refine (largeLimits_layerDown_subset hS (show Y.Nonempty from ⟨b,hb⟩)
      (isClosed_closure.union (isClosed_closure.isCompact.image cont).isClosed) ?_).1
    rintro b (hc | ⟨a,ha,rfl⟩)
    · exact ⟨fin _ (old hc),all _ hc⟩
    have eq : {i | code U a i = true} = U a := Set.ext (code_true_iff U a)
    rw [eq]
    exact ⟨(good a ha).1,(good a ha).2.1⟩
  have splitH (t) (ht : t ∈ H) : t ∈ K ∨ ∃ b ∈ B, t ⊆ U b := by
    obtain ⟨a,(hc | ⟨b,hb,rfl⟩),sub⟩ := ht
    · exact Or.inl (down _ (old hc) _ sub)
    exact Or.inr ⟨b,hb,fun i hi => (code_true_iff U b i).mp (sub hi)⟩
  have bd : ∀ t ∈ H, t ∉ K → t.ncard ≤ M := by
    intro t ht no
    obtain ⟨b,hb,sub⟩ := (splitH t ht).resolve_left no
    exact (Set.ncard_le_ncard sub (good b hb).1).trans (good b hb).2.2
  obtain ⟨l,j,p,x⟩ := bounded_extension_limits hp pres.univ base bd
  -- If the spectral index has no gap, the map added no points at all.
  have size : ∀ t ∈ H, t ∉ K → t.ncard ≤ limit := by
    intro t ht no
    obtain ⟨b,hb,sub⟩ := (splitH t ht).resolve_left no
    have strict : {i | b i = true} ⊂ U b := by
      refine ⟨inc b,fun rev => no (down _ (small hb) _ (sub.trans rev))⟩
    have gap := Set.ncard_lt_ncard strict (good b hb).1
    rw [(rank b (fin _ (small hb))).2] at gap
    have force : ∀ n, ({i | b i = true} : Set ℕ).ncard ≤ n →
        n < Nat.nth (· ∈ R) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact gap
      | succ n _ ih =>
        exact Nat.lt_of_le_of_lt ih ((Nat.nth_strictMono (p := (· ∈ R)) hR) (Nat.lt_succ_self n))
    exact (bd t ht no).trans ((le_max_iff.mp fits).resolve_left (force d (bounded b hb)).not_ge)
  have early : ∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K := by
    intro t ht low
    rcases splitH t ht with old | ⟨b,hb,sub⟩
    · exact old
    exact down _ (small hb) _ fun i hi => (add b i (sub hi)).resolve_right
      fun h => (low i hi).not_ge ((le_max_left _ _).trans h.2)
  refine ⟨H,base,pres,?_,x,l,j,p,size,early⟩
  refine (keep H pres.univ base ?_ ?_ ?_).2.2
  · intro n
    exact ⟨M+1,fun t ht big => ⟨t,by_contra fun no => (Nat.not_succ_le_self M)
      (big.trans (bd _ ht no)),fun _ hi _ => hi⟩⟩
  · intro t ht
    rcases splitH t ht with h | ⟨b,hb,sub⟩
    · exact ⟨t,h,fun _ hi _ => hi⟩
    exact ⟨_,small hb,fun i hi out => (add b i (sub hi)).resolve_right (fun a => out a.1)⟩
  intro t near
  refine ⟨fun ht => ?_,fun ht => base ht⟩
  by_contra no
  obtain ⟨b,hb,sub⟩ := (splitH _ ht).resolve_left no
  have card := bd _ ht no
  rw [Set.ncard_coe_finset] at card
  have le : g t.card ≤ N :=
    (Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le card))).trans
      (le_max_right _ _)
  exact no (down _ (small hb) _ fun i hi => (add b i (sub hi)).resolve_right
    fun a => (near i hi).not_ge (le.trans a.2))

/-- Protect every face test on a prescribed finite initial segment. -/
theorem exists_spectrum_extension_of_bound_prefix
    {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d limit : ℕ}
    (fits : Nat.nth (· ∈ S) d ≤ max d limit)
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∀ n : ℕ, ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ limit) ∧
      ∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K := by
  exact spectrum_extension_with_sizes hS hS hp cost fits all fun _ _ =>
    Nat.nth_mem_of_infinite (p := (· ∈ S)) hS _

/-- If all small sizes are allowed, a zero bound suffices. Otherwise
use the allowed size of index d as an upper bound on the new faces. -/
theorem exists_spectrum_extension_of_bound {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d limit : ℕ}
    (fits : Nat.nth (· ∈ S) d ≤ max d limit)
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      ∀ t ∈ H, t ∉ K → t.ncard ≤ limit := by
  obtain ⟨H,sub,pres,cu,x,l,j,p,bd,_⟩ :=
    exists_spectrum_extension_of_bound_prefix hS hp cost fits all 0
  exact ⟨H,sub,pres,cu,x,l,j,p,bd⟩

/-- Keep every old face and the entire budget. If the closure above d
already uses permitted sizes, only the smaller generators need padding. -/
theorem exists_bounded_spectrum_extension {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d : ℕ}
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      ∀ t ∈ H, t ∉ K → t.ncard ≤ Nat.nth (· ∈ S) d := by
  exact exists_spectrum_extension_of_bound hS hp cost (le_max_right _ _) all

/-- Once the budget exceeds d+1, every small maximal support meets one
finite set. We may insert zero into the padding spectrum for free, since
the compact family being padded has no empty support. -/
theorem exists_bounded_spectrum_extension_of_high_prefix
    {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d limit : ℕ}
    (fits : Nat.nth (· ∈ insert 0 S) d ≤ max d limit)
    (high : ∃ r, d+1 < u r)
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∀ n : ℕ, ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ limit) ∧
      ∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K := by
  have hR : (insert 0 S).Infinite := hS.mono (Set.subset_insert _ _)
  apply spectrum_extension_with_sizes hS hR hp cost fits all
  obtain ⟨r,hr⟩ := high
  have bad : ¬ ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (failureEdges K (d+1)) D :=
    fun h => hr.not_ge ((cost r _).mp h)
  push Not at bad
  obtain ⟨D,_,hit⟩ := bad
  obtain ⟨_,fin,_,_⟩ := (tracePresentation_iff _ _).mp hp
  intro b hb
  have pos : 0 < ({j | b j = true} : Set ℕ).ncard := by
    obtain ⟨c,⟨⟨hc,mx⟩,sz⟩,eq⟩ := closure_iff_finite_agreement.mp hb _ D.finite_toSet
    obtain ⟨t,et⟩ := (fin _ hc).exists_finset_coe
    have mem : ∃ j ∈ D, b j = true := by
      by_contra! no
      obtain ⟨i,_,fresh⟩ := Set.infinite_univ.exists_notMem_finset (t ∪ D)
      simp only [Finset.mem_union,not_or] at fresh
      have dis : Disjoint (insert i t) D := by
        refine Finset.disjoint_insert_left.mpr ⟨fresh.2,Finset.disjoint_left.mpr ?_⟩
        intro j hj hjD
        have h : j ∈ {k | c k = true} := et ▸ (show j ∈ (t : Set ℕ) from hj)
        exact no j hjD ((eq j hjD).symm.trans h)
      have card : (insert i t).card ≤ d+1 := by
        rw [← et,Set.ncard_coe_finset] at sz
        rw [Finset.card_insert_of_notMem fresh.1]
        exact Nat.succ_le_succ sz
      have face : (↑(insert i t) : Set ℕ) ∈ K :=
        by_contra fun miss => (not_hits_minimalEdges_iff.mpr ⟨_,card,dis,miss⟩) hit
      rw [← et] at mx
      exact fresh.1 (mx _ face (Finset.coe_subset.mpr (Finset.subset_insert _ _))
        (Finset.mem_insert_self _ _))
    obtain ⟨j,_,hj⟩ := mem
    have old : closure (maximalPatterns K) ⊆ supportSpace K :=
      closure_minimal (fun _ h => h.1) ((tracePresentation_iff _ _).mp hp).2.2.2.1
    have ho : b ∈ closure (maximalPatterns K) := by
      apply closure_mono _ hb
      exact fun _ h => h.1
    exact (Set.ncard_pos (fin _ (old ho))).mpr ⟨j,hj⟩
  have lt := (Nat.nth_strictMono (p := (· ∈ insert 0 S)) hR) pos
  exact (Set.mem_insert_iff.mp (Nat.nth_mem_of_infinite (p := (· ∈ insert 0 S)) hR _)).resolve_left
    (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt lt))

/-- The improved bound with no extra initial segment prescribed. -/
theorem exists_bounded_spectrum_extension_of_high {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) {d limit : ℕ}
    (fits : Nat.nth (· ∈ insert 0 S) d ≤ max d limit)
    (high : ∃ r, d+1 < u r)
    (all : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) :
    ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      ∀ t ∈ H, t ∉ K → t.ncard ≤ limit := by
  obtain ⟨H,sub,pres,cu,x,l,j,p,bd,_⟩ :=
    exists_bounded_spectrum_extension_of_high_prefix hS hp cost fits high all 0
  exact ⟨H,sub,pres,cu,x,l,j,p,bd⟩

/-- Even without inclusion or a budget constraint, agreement on large
faces forces the spectrum condition on the closure at that threshold. -/
theorem sizes_of_large_agreement {K H : Set (Set ℕ)} {S : Set ℕ} {d : ℕ}
    (ph : TracePresentation S H)
    (agree : ∀ t : Set ℕ, d ≤ t.ncard → (t ∈ K ↔ t ∈ H)) :
    ∀ b ∈ closure (largeMaximalPatterns K d), ({i | b i = true} : Set ℕ).ncard ∈ S := by
  obtain ⟨_,fin,_,_,sz⟩ := (tracePresentation_iff _ _).mp ph
  have inc : largeMaximalPatterns K d ⊆ maximalPatterns H := by
    rintro b ⟨⟨old,mx⟩,big⟩
    exact ⟨(agree _ big).mp old,fun t ht sub =>
      mx t ((agree t (big.trans (Set.ncard_le_ncard sub (fin _ ht)))).mpr ht) sub⟩
  exact fun b hb => sz b (closure_mono inc hb)

/-- A bounded extension to a new spectrum exists exactly when a single
closed tail of maximal supports already satisfies the size constraint. -/
theorem bounded_spectrum_extension_iff {K : Set (Set ℕ)} {S : Set ℕ} {u : ℕ → ℕ}
    (hS : S.Infinite) (hp : TracePresentation Set.univ K)
    (cost : BudgetMatches (failureEdges K) u) :
    (∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) u ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      ∃ M, ∀ t ∈ H, t ∉ K → t.ncard ≤ M) ↔
    ∃ d, ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S := by
  constructor
  · rintro ⟨H,sub,ph,_,_,_,_,_,M,bd⟩
    refine ⟨M,sizes_of_large_agreement ph fun t big => ⟨fun h => sub h,fun h => ?_⟩⟩
    exact by_contra fun no => (Nat.not_succ_le_self M) (big.trans (bd t h no))
  rintro ⟨d,all⟩
  obtain ⟨H,sub,ph,cu,x,l,j,p,bd⟩ := exists_bounded_spectrum_extension hS hp cost all
  exact ⟨H,sub,ph,cu,x,l,j,p,_,bd⟩

end InfiniteFamilies
