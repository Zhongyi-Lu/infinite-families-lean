import InfiniteFamilies.PairDomination

/-! Separate the part of a dual functional carried by tests attaining one from the remaining part. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y e : V} {s : ℝ}

theorem gap_split {T : Set (V →ₗ[ℝ] ℝ)} (d : Norms T)
    (x : V) (h : ∀ g ∈ T, g x ≠ 1 → g x ≤ r)
    {f : V →L[ℝ] ℝ} (b : ‖f‖ ≤ 1) :
    ∃ (G H : V →ₗ[ℝ] ℝ) (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ G x = a ∧ H x ≤ (1-a)*r ∧
      (∀ y, G y ≤ a * ‖y‖) ∧ (∀ y, H y ≤ (1-a) * ‖y‖) ∧ ∀ y, G y + H y = f y := by
  obtain ⟨F,m,p⟩ := diagonal_extension d x b
  let G := F.comp (LinearMap.inl ℝ V V)
  let H := F.comp (LinearMap.inr ℝ V V)
  have E (u v) : F (u,v) = G u + H v := by
    change F (u,v) = F (u,0) + F (0,v)
    rw [← map_add]
    simp
  have Z (y) : ∀ g ∈ T, g y ≤ ‖y‖ := (d _ _).mp le_rfl
  refine ⟨G,H,G x,?_,?_,rfl,?_,?_,?_,fun y => (E y y).symm.trans (m y)⟩
  · have l := p (-x) 0 0 (fun g _ e => by simp [e]) (fun g _ _ => by simp)
    simpa [E] using l
  · have l := p x 0 1 (fun g _ e => e.le) (fun g _ _ => by simp)
    simpa [E] using l
  · have l := p (r • x) x r (fun g _ e => by simp [e]) h
    rw [E,map_smul,smul_eq_mul] at l
    linarith
  · intro y
    have l := p (y-‖y‖ • x) 0 0 (by
      intro g n e
      simpa [e] using sub_nonpos.mpr (Z y g n)) (fun g _ _ => by simp)
    rw [E,map_zero,map_sub,map_smul,smul_eq_mul] at l
    linarith
  intro y
  have l := p (‖y‖ • x) y ‖y‖ (fun g _ e => by simp [e]) (fun g n _ => Z y g n)
  rw [E,map_smul,smul_eq_mul] at l
  linarith

theorem scaled_test {G : V →ₗ[ℝ] ℝ} (p : 0 < a) (u : ∀ y, G y ≤ a * ‖y‖) :
    ∃ L : V →L[ℝ] ℝ, ‖L‖ ≤ 1 ∧ ∀ y, a * L y = G y := by
  have h (y : V) : (a⁻¹ • G) y ≤ ‖y‖ := by
    change a⁻¹ * G y ≤ ‖y‖
    exact (inv_mul_le_iff₀ p).mpr (u y)
  obtain ⟨L,b,d⟩ := continuous_test _ h
  refine ⟨L,b,fun y => ?_⟩
  rw [d,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ p.ne']

end
end InfiniteFamilies.Coordinate.OrderedPairs
