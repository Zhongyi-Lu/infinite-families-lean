import InfiniteFamilies.BlockMask

/-! Uniform dyadic approximation on any centered ball contained in the closed hull. -/
namespace InfiniteFamilies.Coordinate.SequenceHull
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections
variable {F : Set (Finset ℕ)} {hf : FullCover F} {P : Partition} {s : Finset ℕ}
variable {f g h : Dual.Star hf} {i j n k : ℕ} {r α c : ℝ}
variable {ε : ℝ}

theorem compact_depth {K : Set (Dual.Star hf)} (d : IsCompact K)
    (b : K ⊆ hull hf) (u : 0 < ε) :
    ∃ n, ∀ f ∈ K, ∃ g ∈ stage hf n, ‖f-g‖ < ε := by
  let U := fun n => ⋃ g ∈ stage hf n, Metric.ball g ε
  have o (n) : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have c : K ⊆ ⋃ n, U n := by
    intro f m
    have h := b m
    rw [hull_eq] at h
    obtain ⟨g,l,t⟩ := Metric.mem_closure_iff.mp h ε u
    obtain ⟨n,r⟩ := Set.mem_iUnion.mp l
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion₂.mpr ⟨g,r,t⟩⟩
  have e : Monotone U := by
    intro i j h x m
    obtain ⟨g,l,t⟩ := Set.mem_iUnion₂.mp m
    exact Set.mem_iUnion₂.mpr ⟨g,stage_mono hf h l,t⟩
  obtain ⟨n,t⟩ := d.elim_directed_cover U o c e.directed_le
  refine ⟨n,fun f m => ?_⟩
  obtain ⟨g,l,h⟩ := Set.mem_iUnion₂.mp (t m)
  exact ⟨g,l,by rwa [← dist_eq_norm]⟩

theorem avoid_initial (hf : FullCover F) (s : Finset ℕ) (u : 0 < ε) :
    ∃ n, ∀ m ≥ n, ∀ f : Dual.Star hf, ‖f‖ ≤ 1 → ∀ t ⊆ s, ¬ Bad f t m 1 (1-ε) := by
  obtain ⟨K,d,h,r⟩ := compact_cover hf s
  obtain ⟨n,a⟩ := compact_depth d h u
  refine ⟨n,fun m e f b t q z => ?_⟩
  obtain ⟨g,l,v⟩ := a _ (r f b)
  have y := z g (stage_mono hf e l) (mask hf s f - g) (by
    intro i hi
    rw [one_smul]
    change cf (mask hf s f) i - cf g i = cf f i - cf g i
    rw [cf_mask]
    simp [cut,q hi])
  linarith

theorem single_failure (p : Independent F P) (u : 0 < ε)
    (h : ∀ n, ∃ f : Dual.Star hf, ‖f‖ ≤ α ∧ ∀ g ∈ stage hf n, ε ≤ ‖f-g‖)
    (l : α ≤ 1) (n k : ℕ) :
    ∃ j > k, ∃ f : Dual.Star hf, ‖f‖ ≤ α ∧ Bad f (P.D j) n 1 (1-ε/2) := by
  obtain ⟨m,b⟩ := avoid_initial hf ((range (k+1)).biUnion P.D) (half_pos u)
  obtain ⟨f,w,e⟩ := h (max m n)
  have t : ∃ j, Bad f (P.D j) (max m n) 1 (1-ε/2) := by
    by_contra! o
    unfold Bad at o
    push Not at o
    choose a d y z r using o
    obtain ⟨g,i,c⟩ := paste_stage p a d
    have q : ‖f-g‖ ≤ 1-(1-ε/2) := by
      apply norm_from_blocks p (by linarith)
      refine fun j => ⟨y j,(r j).le,fun x hx => ?_⟩
      rw [z j x hx,one_smul]
      change cf f x - cf g x = cf f x - cf (a j) x
      rw [c j x hx]
    linarith [e g i]
  obtain ⟨j,r⟩ := t
  have d : k < j := by
    by_contra! a
    exact b _ (le_max_left _ _) _ (w.trans l) _ (fun _ hi => mem_biUnion.mpr
      ⟨j,mem_range.mpr (Nat.lt_succ_of_le a),hi⟩) r
  exact ⟨j,d,f,w,fun g v => r g (stage_mono hf (le_max_right _ _) v)⟩

end
end InfiniteFamilies.Coordinate.SequenceHull
