import InfiniteFamilies.SharpSpectrum
import InfiniteFamilies.FaceNorm
import InfiniteFamilies.NewPair

/-!
Changing spectrum at the sharp size bound while controlling all
finite-coordinate combinatorial norms. The upper comparison is for the
identity on coordinates. No change of basis is involved.
-/

namespace InfiniteFamilies

variable {K : Set (Set ℕ)} {v : ℕ → ℕ} {S : Set ℕ} {d : ℕ}

/-- Once a budget exceeds the optimal new-face bound, one can protect
any finite initial segment and cover every output face by two old faces. -/
theorem spectrumExtension_two_cover (hS : S.Infinite)
    (hp : TracePresentation Set.univ K) (cost : BudgetMatches (failureEdges K) v)
    (tail : ∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S)
    (enough : ∃ r, spectrumExtensionBound S v d < v r) (n : ℕ) :
    ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) v ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ spectrumExtensionBound S v d) ∧
      (∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K) ∧
      (∀ t ∈ H, ∃ a ∈ K, ∃ b ∈ K, t ⊆ a ∪ b) ∧
      ∀ D w, faceNorm K D w ≤ faceNorm H D w ∧ faceNorm H D w ≤ 2 * faceNorm K D w := by
  let M := spectrumExtensionBound S v d
  obtain ⟨r,hr⟩ := enough
  have fail : ¬ ∀ D : Finset ℕ, D.card ≤ r → ¬ Hits (failureEdges K M) D :=
    fun h => hr.not_ge ((cost r _).mp h)
  push Not at fail
  obtain ⟨D,_,hit⟩ := fail
  obtain ⟨m,below⟩ := D.finite_toSet.exists_le
  obtain ⟨H,sub,pres,cu,x,l,j,p,bd,early⟩ := spectrumExtension_upper_prefix hS
    (le_refl M) K hp cost tail (max n (m+1))
  obtain ⟨_,fin,down,_⟩ := (tracePresentation_iff _ _).mp pres
  have cover : ∀ t ∈ H, ∃ a ∈ K, ∃ b ∈ K, t ⊆ a ∪ b := by
    intro t ht
    by_cases old : t ∈ K
    · exact ⟨t,old,t,old,Set.subset_union_left⟩
    -- The part meeting the deletion is protected by finite agreement.
    have front : t ∩ (D : Set ℕ) ∈ K := by
      apply early _ (down _ ht _ Set.inter_subset_left)
      exact fun i hi => (Nat.lt_succ_of_le (below i hi.2)).trans_le (le_max_right _ _)
    -- The rest is a short set disjoint from the deletion.
    have back : t \ (D : Set ℕ) ∈ K := by
      have f : (t \ (D : Set ℕ)).Finite := (fin _ ht).sdiff
      obtain ⟨a,eq⟩ := f.exists_finset_coe
      rw [← eq]
      have inc : (a : Set ℕ) ⊆ t := by rw [eq]; exact Set.sdiff_subset
      have card := (Set.ncard_le_ncard inc (fin _ ht)).trans (bd _ ht old)
      rw [Set.ncard_coe_finset] at card
      have dis : Disjoint a D := Finset.disjoint_left.mpr fun i hi =>
        (show i ∈ t \ (D : Set ℕ) from eq ▸ (show i ∈ (a : Set ℕ) from hi)).2
      exact by_contra fun bad => (not_hits_minimalEdges_iff.mpr ⟨_,card,dis,bad⟩) hit
    refine ⟨_,front,_,back,fun i hi => ?_⟩
    by_cases h : i ∈ D
    · exact Or.inl ⟨hi,h⟩
    exact Or.inr ⟨hi,h⟩
  have ne : K.Nonempty := ⟨_,((tracePresentation_iff _ _).mp hp).1⟩
  exact ⟨H,sub,pres,cu,x,l,j,p,bd,
    fun t ht low => early _ ht (fun i hi => (low i hi).trans_le (le_max_left _ _)),
    cover,faceNorm_of_two_cover ne sub cover⟩

/-- Each missing positive size at or below the cutoff can force the ratio two
on a pair of coordinates in every extension, even with an unbounded budget. -/
theorem exists_forced_norm_ratio_two (hS : S.Infinite) {j : ℕ}
    (pos : 0 < j) (le : j ≤ d) (miss : j ∉ S) :
    ∃ K v, TracePresentation Set.univ K ∧ BudgetMatches (failureEdges K) v ∧
      (¬ ∃ M, ∀ i, v i ≤ M) ∧ (∀ i, ({i} : Set ℕ) ∈ K) ∧
      (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) ∧
      ∀ H, K ⊆ H → TracePresentation S H →
        ∃ D : Finset ℕ, ∃ w : ℕ → ℝ, D.card = 2 ∧ (∀ i ∉ D, w i = 0) ∧
          faceNorm K D w = 1 ∧ faceNorm H D w = 2 := by
  obtain ⟨K,u,pres,cost,ub,single,tail,_,_,force⟩ := exists_new_pair_at_gap hS pos miss
  have inc : largeMaximalPatterns K (d+1) ⊆ largeMaximalPatterns K (j+1) :=
    fun _ h => ⟨h.1,(Nat.succ_le_succ le).trans h.2⟩
  refine ⟨K,u,pres,cost,ub,single,fun b hb => tail b (closure_mono inc hb),?_⟩
  intro H sub ph
  obtain ⟨y,_,change⟩ := force H sub ph
  obtain ⟨fresh,old⟩ := change 0 pos
  have down := ((tracePresentation_iff _ _).mp pres).2.2.1
  exact ⟨_,_,faceNorm_sharp_of_new_pair down single old fresh⟩

/-- Uniform norm comparison for unbounded budgets and families containing
all singletons, at the sharp new-face bound and on the original coordinates. -/
def SpectrumNormBound (S : Set ℕ) (d : ℕ) (C : ℝ) : Prop :=
  ∀ K v, TracePresentation Set.univ K → BudgetMatches (failureEdges K) v →
    (¬ ∃ M, ∀ i, v i ≤ M) → (∀ i, ({i} : Set ℕ) ∈ K) →
    (∀ b ∈ closure (largeMaximalPatterns K (d+1)), ({i | b i = true} : Set ℕ).ncard ∈ S) →
    ∀ n : ℕ, ∃ H, K ⊆ H ∧ TracePresentation S H ∧ BudgetMatches (failureEdges H) v ∧
      largeLimits H = largeLimits K ∧ tailLinks H = tailLinks K ∧
      strongOmega H = strongOmega K ∧ cbOmega H = cbOmega K ∧
      (∀ t ∈ H, t ∉ K → t.ncard ≤ spectrumExtensionBound S v d) ∧
      (∀ t ∈ H, (∀ i ∈ t, i < n) → t ∈ K) ∧
      ∀ D w, faceNorm K D w ≤ faceNorm H D w ∧ faceNorm H D w ≤ C * faceNorm K D w

private theorem level_le_of_no_gap (all : ∀ j, 0 < j → j ≤ d → j ∈ S) :
    Nat.nth (· ∈ insert 0 S) d ≤ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have le := ih fun j p h => all j p (h.trans (Nat.le_succ _))
    by_contra! lt
    have mem : k+1 ∈ insert 0 S := Set.mem_insert_of_mem _ (all _ (Nat.succ_pos _) le_rfl)
    exact (Nat.not_succ_le_self _) ((Nat.le_nth_of_lt_nth_succ lt mem).trans le)

/-- Among comparison factors at least one, exactly one or two is optimal.
A missing positive size at most d is the only obstruction to factor one. -/
theorem spectrumNormBound_iff (hS : S.Infinite) {C : ℝ} (one : 1 ≤ C) :
    SpectrumNormBound S d C ↔ 2 ≤ C ∨ ∀ j, 0 < j → j ≤ d → j ∈ S := by
  constructor
  · intro lift
    refine or_iff_not_imp_left.mpr fun lt j pos le => ?_
    by_contra miss
    obtain ⟨A,u,pres,cost,ub,single,tail,force⟩ :=
      exists_forced_norm_ratio_two hS pos le miss
    obtain ⟨H,sub,ph,_,_,_,_,_,_,_,bound⟩ := lift A u pres cost ub single tail 0
    obtain ⟨D,w,_,_,lo,hi⟩ := force H sub ph
    have ineq := (bound D w).2
    rw [lo,hi,mul_one] at ineq
    exact lt ineq
  intro cond A u pres cost ub _ tail n
  have unb (M : ℕ) : ∃ r, M < u r := by
    by_contra! h
    exact ub ⟨M,h⟩
  have empty := ((tracePresentation_iff _ _).mp pres).1
  have nn := faceNorm_nonneg (show A.Nonempty from ⟨_,empty⟩)
  rcases cond with two | all
  · obtain ⟨H,sub,ph,cu,x,l,j,p,bd,early,_,norm⟩ :=
      spectrumExtension_two_cover hS pres cost tail (unb _) n
    refine ⟨H,sub,ph,cu,x,l,j,p,bd,early,fun D w => ?_⟩
    exact ⟨(norm D w).1,(norm D w).2.trans (mul_le_mul_of_nonneg_right two (nn D w))⟩
  have fit := (level_le_of_no_gap all).trans (le_max_left d 0)
  obtain ⟨H,sub,ph,_,_,_,_,_,bd⟩ :=
    exists_bounded_spectrum_extension_of_high hS pres cost fit (unb _) tail
  have fin := ((tracePresentation_iff _ _).mp ph).2.1
  have eq : H = A := by
    refine Set.Subset.antisymm (fun t ht => ?_) sub
    by_contra no
    have pos := (Set.ncard_pos (fin _ ht)).mpr (Set.ne_empty_iff_nonempty.mp
      (fun e => no (e.symm ▸ empty)))
    exact pos.not_ge (bd _ ht no)
  rw [eq] at ph
  refine ⟨A,Set.Subset.rfl,ph,cost,rfl,rfl,rfl,rfl,fun _ ht no => (no ht).elim,
    fun _ ht _ => ht,fun D w => ⟨le_rfl,?_⟩⟩
  simpa using mul_le_mul_of_nonneg_right one (nn D w)

end InfiniteFamilies
