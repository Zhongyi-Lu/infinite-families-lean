import InfiniteFamilies.DerivativePresentation

/-!
A jump of d above a uniform bound on the old local cost forces a new face
at least as large as the element of index d in the spectrum (starting at
zero). Compactness makes each additional fresh point cost a whole step
in the spectrum. The final step uses an entire old nonface.
-/

namespace InfiniteFamilies

variable {S : Set ℕ} {K L : Set (Set ℕ)} {u v : ℕ → ℕ}

/-- All supports containing F can be covered by finitely many cones of
supersets. A support containing F and a point outside their finite stock
must strictly contain one of the bases. -/
private theorem spectrum_step {T : Branch → Set ℕ} (hc : ClopenTests T)
    (hf : ∀ x, (T x).Finite) (hs : ∀ x, (T x).ncard ∈ S)
    (hS : S.Infinite) (F : Finset ℕ) (n : ℕ)
    (bound : ∀ x, (F : Set ℕ) ⊆ T x → Nat.nth (· ∈ S) n ≤ (T x).ncard) :
    ∃ B : Finset ℕ, ∀ y, (F : Set ℕ) ⊆ T y → ∀ i ∈ T y, i ∉ B →
      Nat.nth (· ∈ S) (n + 1) ≤ (T y).ncard := by
  let X := {x | (F : Set ℕ) ⊆ T x}
  let V (x : Branch) := ⋂ i ∈ T x, {y | i ∈ T y}
  have closed : IsClosed X := by
    have eq : X = ⋂ i ∈ F, {x | i ∈ T x} := by
      ext x
      simp [X, Set.subset_def]
    rw [eq]
    exact (isClopen_biInter_finset fun i _ => hc i).isClosed
  have op (x) (_ : x ∈ X) : IsOpen (V x) :=
    (hf x).isOpen_biInter (fun i _ => (hc i).isOpen)
  have cover : X ⊆ ⋃ x ∈ X, V x := fun y hy =>
    Set.mem_iUnion₂.mpr ⟨y, hy, Set.mem_iInter₂.mpr fun _ hi => hi⟩
  obtain ⟨I, sub, fin, cov⟩ := closed.isCompact.elim_finite_subcover_image op cover
  have stock := fin.biUnion (t := T) fun x _ => hf x
  refine ⟨stock.toFinset, ?_⟩
  intro y hy i hi fresh
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (cov hy)
  have lt : T x ⊂ T y := by
    refine ⟨fun j hj => Set.mem_iInter₂.mp hxy j hj, fun h => fresh ?_⟩
    exact stock.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨x, hx, h hi⟩)
  have gap := (bound x (sub hx)).trans_lt (Set.ncard_lt_ncard lt (hf y))
  have inc := Nat.nth_strictMono (p := fun m => m ∈ S) hS
  have range : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hS
  obtain ⟨j, hj⟩ := range.symm ▸ hs y
  rw [← hj] at gap ⊢
  exact inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp gap))

private theorem spectrum_start (hS : S.Infinite) {m : ℕ} (hm : m ∈ S) :
    Nat.nth (· ∈ S) 0 ≤ m := by
  have range : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hS
  obtain ⟨j, hj⟩ := range.symm ▸ hm
  rw [← hj]
  exact (Nat.nth_strictMono (p := fun n => n ∈ S) hS).monotone (Nat.zero_le j)

/-- Take n fresh steps within any infinite set while avoiding the deletion D.
Every step raises the required index by at least one. -/
private theorem spectrum_chain {T : Branch → Set ℕ} (hc : ClopenTests T)
    (hf : ∀ x, (T x).Finite) (hs : ∀ x, (T x).ncard ∈ S)
    (hS : S.Infinite) {U : Set ℕ} (inf : U.Infinite) (D F : Finset ℕ) (j : ℕ)
    (bound : ∀ x, (F : Set ℕ) ⊆ T x → Nat.nth (· ∈ S) j ≤ (T x).ncard) (n : ℕ) :
    ∃ t : Finset ℕ, (t : Set ℕ) ⊆ U ∧ t.card = n ∧ Disjoint t D ∧
      ∀ x, ((F ∪ t : Finset ℕ) : Set ℕ) ⊆ T x → Nat.nth (· ∈ S) (n + j) ≤ (T x).ncard := by
  induction n with
  | zero => exact ⟨∅, by simp, rfl, by simp, by simpa using bound⟩
  | succ n ih =>
    obtain ⟨t, sub, size, dis, low⟩ := ih
    obtain ⟨B, next⟩ := spectrum_step hc hf hs hS (F ∪ t) _ low
    obtain ⟨i, hi, fresh⟩ := inf.exists_notMem_finset (D ∪ B ∪ t)
    simp only [Finset.mem_union, not_or] at fresh
    refine ⟨insert i t, ?_, by rw [Finset.card_insert_of_notMem fresh.2, size],
      Finset.disjoint_insert_left.mpr ⟨fresh.1.1, dis⟩, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hi sub
    intro x hx
    rw [Nat.succ_add]
    apply next x _ i (hx (Finset.mem_union_right _ (Finset.mem_insert_self _ _))) fresh.1.2
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hx (Finset.mem_union_left _ h)
    · exact hx (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))

private theorem cost_forces_faces (hu : BudgetMatches (failureEdges L) u)
    {p r : ℕ} (hp : 2 ≤ p) (he : u r = p) :
    ∃ D : Finset ℕ, D.card ≤ r ∧ ∀ t : Finset ℕ, t.card ≤ p - 1 →
      Disjoint t D → (t : Set ℕ) ∈ L := by
  have h : ¬ ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (failureEdges L (p - 1)) D :=
    fun h => (show ¬ u r ≤ p - 1 by omega) ((hu r _).mp h)
  push Not at h
  obtain ⟨D, hd, hit⟩ := h
  exact ⟨D, hd, fun t size dis => by
    by_contra bad
    exact (not_hits_minimalEdges_iff.mpr ⟨t, size, dis, bad⟩) hit⟩

/-- No containment between K and L is needed. Raising the cost above k
forces a large face outside K whenever k bounds all old costs. -/
theorem exists_large_new_face (hS : S.Infinite) (hk : TracePresentation S K)
    (hl : TracePresentation S L) (hv : BudgetMatches (failureEdges K) v)
    (hu : BudgetMatches (failureEdges L) u) {k r : ℕ} (old : ∀ i, v i ≤ k)
    (jump : k < u r) :
    ∃ a ∈ L, a ∉ K ∧ Nat.nth (· ∈ S) (u r - k) ≤ a.ncard := by
  obtain ⟨T, hc, hf, hs, hL⟩ := hl
  have pos : 0 < k := ((hv.monotone_pos hk.univ).2 0).trans_le (old 0)
  obtain ⟨D, _, hit⟩ := cost_forces_faces hu (show 2 ≤ u r by omega) rfl
  obtain ⟨F, _, size, dis, low⟩ := spectrum_chain hc hf hs hS Set.infinite_univ D ∅ 0
    (fun x _ => spectrum_start hS (hs x)) (u r - k - 1)
  simp only [Finset.empty_union, Nat.add_zero] at low
  obtain ⟨B, next⟩ := spectrum_step hc hf hs hS F _ low
  obtain ⟨t, small, bad, free⟩ := (budgetMatches_le_iff_avoid hk.univ hv (fun _ => k)).mp old
    _ (D ∪ B) le_rfl
  obtain ⟨dt, bt⟩ := Finset.disjoint_union_right.mp free
  have face := hit (F ∪ t) ((Finset.card_union_le _ _).trans (by omega))
    (Finset.disjoint_union_left.mpr ⟨dis, dt⟩)
  obtain ⟨x, hx⟩ := (hL _).mp face
  have tx : (t : Set ℕ) ⊆ T x := fun _ hi => hx (Finset.mem_union_right _ hi)
  obtain ⟨empty, _, down, _⟩ := (tracePresentation_iff _ _).mp hk
  have ne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun e => bad (by simpa [e] using empty)
  obtain ⟨i, hi⟩ := ne
  refine ⟨T x, (hL _).mpr ⟨x, Set.Subset.rfl⟩, fun mem => bad (down _ mem _ tx), ?_⟩
  rw [show u r - k = u r - k - 1 + 1 by omega]
  exact next x (fun _ h => hx (Finset.mem_union_left _ h)) i (tx hi)
    (Finset.disjoint_left.mp bt hi)

/-- A single finite support already witnesses the sharp worst-case bound
for the constant target p. -/
theorem exists_sharp_lower (hS : S.Infinite) {p : ℕ} (hp : 2 ≤ p) :
    ∃ K, TracePresentation S K ∧ BudgetMatches (failureEdges K) (fun _ => 1) ∧
      ∀ (L : Set (Set ℕ)) (M : ℕ), TracePresentation S L → K ⊆ L →
        BudgetMatches (failureEdges L) (fun _ => p) →
        (∀ a ∈ L, a ∉ K → a.ncard ≤ M) → Nat.nth (· ∈ S) (p - 1) ≤ M := by
  obtain ⟨n, hn⟩ := hS.nonempty
  let A := Finset.range n
  have hg := global_budget_powerset (w := fun _ => 1) hS monotone_const
    (fun _ => Nat.zero_lt_one) A.finite_toSet (by simpa only [A, Set.ncard_coe_finset, Finset.card_range] using hn)
  obtain ⟨_, hk, _, _, v, hv, one⟩ := (global_budget_iff _ _ _).mp hg
  have eq : v = fun _ => 1 :=
    le_antisymm one (fun i => (hv.monotone_pos hk.univ).2 i)
  subst v
  refine ⟨_, hk, hv, ?_⟩
  intro L M hl _ hu bd
  obtain ⟨a, ha, bad, size⟩ := exists_large_new_face hS hk hl hv hu
    (k := 1) (r := 0) (fun _ => le_rfl) hp
  exact size.trans (bd a ha bad)

/-- An infinite set carrying no old (p - 1)-face suffices for the full
lower bound, even when the original family contains large faces elsewhere. -/
theorem exists_large_new_face_of_infinite (hS : S.Infinite) (hk : TracePresentation S K)
    (hl : TracePresentation S L) (hu : BudgetMatches (failureEdges L) u)
    {p r : ℕ} (hp : 2 ≤ p) (he : u r = p) (U : Set ℕ) (inf : U.Infinite)
    (avoid : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card = p - 1 → (t : Set ℕ) ∉ K) :
    ∃ a ∈ L, a ∉ K ∧ Nat.nth (· ∈ S) (p - 1) ≤ a.ncard := by
  obtain ⟨D, _, hit⟩ := cost_forces_faces hu hp he
  obtain ⟨T, hc, hf, hs, hL⟩ := hl
  obtain ⟨t, sub, size, dis, low⟩ := spectrum_chain hc hf hs hS inf D ∅ 0
    (fun x _ => spectrum_start hS (hs x)) (p - 1)
  simp only [Finset.empty_union, Nat.add_zero] at low
  obtain ⟨x, hx⟩ := (hL _).mp (hit t size.le dis)
  have down := ((tracePresentation_iff _ _).mp hk).2.2.1
  exact ⟨T x, (hL _).mpr ⟨x, Set.Subset.rfl⟩,
    fun mem => avoid t sub size (down _ mem _ hx), low x hx⟩

/-- After the deletion, one specified point may already force a positive
support. Each additional point then costs another step in the spectrum. -/
theorem exists_large_new_face_of_singleton (hS : S.Infinite) (hk : TracePresentation S K)
    (hl : TracePresentation S L) (hu : BudgetMatches (failureEdges L) u)
    {p r : ℕ} (hp : 2 ≤ p) (he : u r = p) [Decidable (0 ∈ S)]
    (avoid : ∀ D : Finset ℕ, D.card ≤ r → ∃ x ∉ D, ∃ U : Set ℕ, U.Infinite ∧
      ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → x ∉ t → t.card = p - 2 → insert x (t : Set ℕ) ∉ K) :
    ∃ a ∈ L, a ∉ K ∧ Nat.nth (· ∈ S) (p - 2 + if 0 ∈ S then 1 else 0) ≤ a.ncard := by
  obtain ⟨D, hd, hit⟩ := cost_forces_faces hu hp he
  obtain ⟨x, free, U, inf, bad⟩ := avoid D hd
  obtain ⟨T, hc, hf, hs, hL⟩ := hl
  have start (b : Branch) (hx : (({x} : Finset ℕ) : Set ℕ) ⊆ T b) :
      Nat.nth (· ∈ S) (if 0 ∈ S then 1 else 0) ≤ (T b).ncard := by
    split
    · rename_i hz
      have pos := (Set.ncard_pos (hf b)).mpr ⟨x, hx (Finset.mem_singleton_self _)⟩
      have gap := (spectrum_start hS hz).trans_lt pos
      have range : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hS
      obtain ⟨j, hj⟩ := range.symm ▸ hs b
      rw [← hj] at gap ⊢
      have inc := Nat.nth_strictMono (p := fun m => m ∈ S) hS
      exact inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp gap))
    · exact spectrum_start hS (hs b)
  obtain ⟨t, sub, size, dis, low⟩ := spectrum_chain hc hf hs hS inf (insert x D) {x} _
    start (p - 2)
  obtain ⟨fresh, dt⟩ := Finset.disjoint_insert_right.mp dis
  have card : (insert x t).card ≤ p - 1 := by
    rw [Finset.card_insert_of_notMem fresh, size]
    omega
  obtain ⟨b, hb⟩ := (hL _).mp (hit _ card (Finset.disjoint_insert_left.mpr ⟨free, dt⟩))
  rw [Finset.singleton_union] at low
  have down := ((tracePresentation_iff _ _).mp hk).2.2.1
  refine ⟨T b, (hL _).mpr ⟨b, Set.Subset.rfl⟩,
    fun mem => bad t sub fresh size (down _ mem _ ?_), low b hb⟩
  rwa [← Finset.coe_insert]

/-- Covering a full finite level over an infinite set forces a generator
at the corresponding spectral index. -/
theorem spectrum_bound_of_level {U : Set ℕ} {d : ℕ} (hS : S.Infinite)
    (hl : TracePresentation S L) (inf : U.Infinite)
    (level : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card ≤ d → (t : Set ℕ) ∈ L) :
    ∃ a ∈ L, Nat.nth (· ∈ S) d ≤ a.ncard := by
  obtain ⟨T,hc,hf,hs,hL⟩ := hl
  obtain ⟨t,sub,sz,_,low⟩ := spectrum_chain hc hf hs hS inf ∅ ∅ 0
    (fun x _ => spectrum_start hS (hs x)) d
  obtain ⟨x,hx⟩ := (hL _).mp (level t sub sz.le)
  simp only [Finset.empty_union,Nat.add_zero] at low
  exact ⟨T x,(hL _).mpr ⟨x,Set.Subset.rfl⟩,low x hx⟩

/-- With one required root, counting begins at the first positive size.
Inserting zero lets the cardinality d serve as the index in both cases. -/
theorem spectrum_bound_of_rooted_level {U : Set ℕ} {d x : ℕ} (hS : S.Infinite)
    (hl : TracePresentation S L) (inf : U.Infinite) (pos : 0 < d)
    (level : ∀ t : Finset ℕ, (t : Set ℕ) ⊆ U → t.card ≤ d-1 →
      (↑(insert x t) : Set ℕ) ∈ L) :
    ∃ a ∈ L, x ∈ a ∧ Nat.nth (· ∈ insert 0 S) d ≤ a.ncard := by
  obtain ⟨T,hc,hf,hs,hL⟩ := hl
  have hR : (insert 0 S).Infinite := hS.mono (Set.subset_insert _ _)
  have sizes : ∀ b, (T b).ncard ∈ insert 0 S :=
    fun b => Set.mem_insert_of_mem _ (hs b)
  have start (b : Branch) (hx : (({x} : Finset ℕ) : Set ℕ) ⊆ T b) :
      Nat.nth (· ∈ insert 0 S) 1 ≤ (T b).ncard := by
    have p := (Set.ncard_pos (hf b)).mpr ⟨x, hx (Finset.mem_singleton_self _)⟩
    have gap := (spectrum_start hR (Set.mem_insert _ _)).trans_lt p
    have range : Set.range (Nat.nth (· ∈ insert 0 S)) = insert 0 S :=
      Nat.range_nth_of_infinite hR
    obtain ⟨j,hj⟩ := range.symm ▸ sizes b
    rw [← hj] at gap ⊢
    have inc := Nat.nth_strictMono (p := (· ∈ insert 0 S)) hR
    exact inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp gap))
  obtain ⟨t,sub,sz,_,low⟩ := spectrum_chain hc hf sizes hR inf ∅ {x} 1 start (d-1)
  obtain ⟨b,hb⟩ := (hL _).mp (level t sub sz.le)
  rw [Finset.singleton_union,Nat.sub_add_cancel pos] at low
  exact ⟨T b,(hL _).mpr ⟨b,Set.Subset.rfl⟩,hb (Finset.mem_insert_self _ _),low b hb⟩

end InfiniteFamilies
