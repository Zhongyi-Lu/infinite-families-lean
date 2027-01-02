import InfiniteFamilies.RowSubmeasure

/-! A uniform finite obstruction for a proposed coordinate presentation.
The representing family must detect large mass already on a single
subface, with a uniform constant outside a finite initial segment. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {W : Set (ℕ → ℝ)} {F : Set (Finset ℕ)} {A : Set ℕ}

variable {φ ψ : SubmeasureCode}

/-- Any submeasure that agrees from below on the tests suffices
to certify membership in the exhaustive ideal. -/
theorem exh_of_face_control (hf : FullCover F)
    (repr : ∀ A, ExhCode φ A ↔ ¬ ContainsC0 F A)
    (agree : ∀ t ∈ F, φ.val t ≤ ψ.val t)
    (small : ExhCode ψ A) : ExhCode φ A := by
  apply (repr A).mpr
  intro copy
  obtain ⟨M⟩ := TestMatrix.of_copy hf copy
  let D : Detector := ⟨M.s,M.w,M.C,M.pos,M.total,M.escape⟩
  have kill : ∀ B, ExhCode φ B → D.NullOn B :=
    fun B h => M.charge_null hf ((repr B).mp h)
  obtain ⟨δ,pd,N,ok⟩ := D.abs_cont kill M.low
  obtain ⟨L,bd⟩ := small δ pd
  let n := max N L
  have tiny := (agree _ (M.face n)).trans (bd _ (M.sub n)
    (fun i hi => (le_max_right _ _).trans (M.escape n i hi)))
  exact (M.big n).not_ge (ok n (le_max_left _ _) _ Subset.rfl tiny)

/-- The continuity modulus depends only on the two presentations. -/
theorem finite_transfer (inc : ∀ A, ExhCode ψ A → ExhCode φ A)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) →
      ψ.val s ≤ δ → φ.val s ≤ ε := by
  by_contra! fail
  choose s late small big using fun n => fail _ (drop_pos n) n
  obtain ⟨N,le⟩ := inc _ (exh_union small) ε pe
  exact (big N).not_ge (le (s N) (fun _ hi => ⟨N,hi⟩) (late N))

theorem uniform_detection (hf : FullCover F) (pt : PointFinite W)
    (repr : ∀ A, ExhRows W A ↔ ¬ HasCopy hf A)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) →
      (∀ t ∈ F, ∀ w ∈ W, mass (s ∩ t) w ≤ δ) → ∀ w ∈ W, mass s w ≤ ε := by
  let φ := rowCode pt
  let ψ := rowCode (faceRows_pt F pt)
  have eq (B) : ExhCode φ B ↔ ¬ ContainsC0 F B := by
    rw [contains_iff hf,← repr]
    exact exh_rowCode pt B
  have agree (t) (ht : t ∈ F) : φ.val t ≤ ψ.val t := by
    refine values_le (ψ.nonneg _) fun w hw => ?_
    have key := row_le (faceRows_pt F pt)
      (show (fun i => if i ∈ t then w i else 0) ∈ faceRows F W from ⟨t,ht,w,hw,rfl⟩) t
    rwa [masked_mass,inter_self] at key
  obtain ⟨δ,pd,N,le⟩ := finite_transfer (fun _ => exh_of_face_control hf eq agree) pe
  refine ⟨δ,pd,N,fun s late bd w hw => (row_le pt hw s).trans (le s late ?_)⟩
  apply values_le pd.le
  rintro _ ⟨t,ht,u,hu,rfl⟩
  rw [masked_mass]
  exact bd _ ht _ hu

end
end InfiniteFamilies.Coordinate
