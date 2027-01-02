import InfiniteFamilies.PairRemote

/-! The exact radial limit changes formula at one third. On the lower branch positive interior suprema can fail to be attained. -/
namespace InfiniteFamilies.Coordinate.OrderedPairs
open Finset Filter Topology
open scoped Classical
noncomputable section
open Boundary BlockMeasure Sections SequenceHull
variable {S : Model} {i j k n : ℕ} {r t a b ε α : ℝ}

namespace Track

variable (D : Track S) {s : ℝ} {f : Y S}

theorem cont_lower (t : ℝ) : Continuous (D.lowerCap t) :=
  (D.cont_escape t).min continuous_const

theorem left_range : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
    self_mem_nhdsWithin

theorem room (q : t < 1/3) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), 1/2 ≤ r*(1-t) ∧ 0 ≤ D.lowerCap t r := by
  have m : 0 < D.lowerCap t 1 := by
    rw [lowerCap,D.escape_one]
    exact lt_min (by linarith) (by norm_num)
  have h : Continuous (fun r : ℝ => r*(1-t)) := by fun_prop
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (h.continuousAt.eventually (le_mem_nhds (show 1/2 < (1:ℝ)*(1-t) by linarith))).and
    ((D.cont_lower t).continuousAt.eventually (le_mem_nhds m))

theorem radial (p : 0 ≤ t) (q : t ≤ 1) :
    Tendsto (fun r : ℝ => coefficient (r • D.point t)) (𝓝[<] 1)
      (𝓝 (max t ((1-t)/2))) := by
  have U : Tendsto (D.cap t) (𝓝[<] 1) (𝓝 (max t ((1-t)/2))) := by
    rw [← D.cap_one p q]
    exact (D.cont_cap t).continuousAt.continuousWithinAt
  have u : ∀ᶠ r : ℝ in 𝓝[<] 1, coefficient (r • D.point t) ≤ D.cap t r :=
    left_range.mono fun _ h => D.cap_upper p q h.1.le h.2.le
  rcases lt_or_ge t (1/3) with l|l
  · have E : D.lowerCap t 1 = max t ((1-t)/2) := by
      rw [lowerCap,D.escape_one,min_eq_left (by linarith),max_eq_right (by linarith)]
    have L : Tendsto (D.lowerCap t) (𝓝[<] 1) (𝓝 (max t ((1-t)/2))) := by
      rw [← E]
      exact (D.cont_lower t).continuousAt.continuousWithinAt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L U ?_ u
    filter_upwards [left_range,D.room l] with r v z
    exact D.remote_lower p q v.1.le v.2 z.1 z.2
  have L : Tendsto (fun r : ℝ => r*t) (𝓝[<] 1) (𝓝 (max t ((1-t)/2))) := by
    have c : Continuous (fun r : ℝ => r*t) := by fun_prop
    have e : max t ((1-t)/2) = 1*t := by rw [max_eq_left (by linarith),one_mul]
    rw [e]
    exact c.continuousAt.continuousWithinAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
    (left_range.mono fun _ h => adm_coeff (D.radial_adm p q h.1.le h.2.le)) u

theorem unattained (p : 0 < t) (q : t < 1/3) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, coefficient (r • D.point t) = D.escape t r ∧
      0 < D.escape t r ∧ ¬ Admits (r • D.point t) (D.escape t r) := by
  have e : Tendsto (D.escape t) (𝓝[<] 1) (𝓝 ((1-t)/2)) := by
    rw [← D.escape_one]
    exact (D.cont_escape t).continuousAt.continuousWithinAt
  have h : Tendsto (fun r : ℝ => 1-r) (𝓝[<] 1) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => 1-r) := by fun_prop
    simpa using (show Tendsto (fun r : ℝ => 1-r) (𝓝[<] (1:ℝ)) (𝓝 (1-(1:ℝ))) from
      c.continuousAt.continuousWithinAt)
  have b : Tendsto (D.center t) (𝓝[<] 1) (𝓝 t) := by
    have v : D.center t 1 = t := by simp [center]
    have c : Tendsto (D.center t) (𝓝[<] 1) (𝓝 (D.center t 1)) :=
      (D.cont_center t).continuousAt.continuousWithinAt
    rwa [v] at c
  have d : Tendsto D.thirdCap (𝓝[<] 1) (𝓝 0) := by
    have v : D.thirdCap 1 = 0 := by simp [thirdCap]
    rw [← v]
    exact D.cont_third.continuousAt.continuousWithinAt
  have g : (0:ℝ) < (1-t)/2 := by linarith
  have a : t ≤ 1 := by linarith
  filter_upwards [left_range,D.room q,h.eventually_lt e g,
    b.eventually_lt e (by linarith),d.eventually_lt e g,
    e.eventually_lt_const (show (1-t)/2 < 1/2 by linarith)] with r v z l m n j
  have P := (sub_pos.mpr v.2).trans l
  have K (s : ℝ) (A : Admits (r • D.point t) s) : s < D.escape t r := by
    rcases D.alternatives p.le a v.1.le A with F|F|F|⟨k,_,F⟩
    · exact F.trans_lt l
    · exact F.trans_lt m
    · exact F.trans_lt n
    rcases A.1.eq_or_lt with rfl|H
    · exact P
    exact lt_of_lt_of_le (lt_mul_of_one_lt_right H (lt_add_of_pos_right _ (wp S k))) F
  have H := D.remote_lower p.le a v.1.le v.2 z.1 z.2
  rw [lowerCap,min_eq_left j.le] at H
  exact ⟨le_antisymm (coeff_le P.le (fun s f => (K s f).le)) H,P,fun f => (K _ f).false⟩

end Track

end
end InfiniteFamilies.Coordinate.OrderedPairs
