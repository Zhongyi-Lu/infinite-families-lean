import InfiniteFamilies.ExhaustionCode

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

structure Detector where
  s : ℕ → Finset ℕ
  w : ℕ → ℕ → ℝ
  C : ℝ
  positive : 0 < C
  bound : ∀ n, mass (s n) (w n) ≤ C
  escape : ∀ n, ∀ i ∈ s n, n ≤ i

namespace Detector
variable (D : Detector) {φ : SubmeasureCode} {A : Set ℕ}

def NullOn (A : Set ℕ) : Prop :=
  NullSeq (fun n => mass ((D.s n).filter (· ∈ A)) (D.w n))

theorem abs_cont (kill : ∀ A, ExhCode φ A → D.NullOn A)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ t ⊆ D.s n,
      φ.val t ≤ δ → mass t (D.w n) ≤ ε := by
  by_contra! fail
  choose q hq t ht small high using fun k => fail _ (drop_pos k) k
  obtain ⟨N,ok⟩ := kill _ (exh_union small) ε pe
  have ub := ok (q N) (hq N)
  apply (high N).not_ge
  apply le_trans _ ((le_abs_self _).trans ub)
  exact mass_mono _ (fun i hi => mem_filter.mpr ⟨ht N hi,⟨N,hi⟩⟩)

end Detector

end
end InfiniteFamilies.Coordinate
