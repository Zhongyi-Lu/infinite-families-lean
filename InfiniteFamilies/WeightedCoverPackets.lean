import InfiniteFamilies.PacketRepresentation

/-! Exhaustion by a single weight restricted to a family of finite sets.
No covering or heredity assumption is needed for the implication. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

def clipped (w : ℕ → ℝ) (i : ℕ) : ℝ := min |w i| 1

theorem clipped_le (s : Finset ℕ) (w : ℕ → ℝ) : mass s (clipped w) ≤ mass s w := by
  refine sum_le_sum fun i _ => ?_
  rw [clipped,abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
  exact min_le_left _ _

theorem clip_packet {w : ℕ → ℝ} {ε : ℝ} (p : 0 < ε) (small : ε < 1) (u : Finset ℕ)
    (large : ε < mass u w) :
    ∃ v ⊆ u, ε < mass v (clipped w) ∧ mass v (clipped w) ≤ 2 := by
  induction u using Finset.induction_on with
  | empty => simp [mass] at large; linarith
  | @insert a u ha ih =>
    by_cases h : ε < mass u w
    · obtain ⟨v,hv,big,b⟩ := ih h
      exact ⟨v,hv.trans (subset_insert _ _),big,b⟩
    have l : ε < |w a| + mass u w := by simpa only [mass,sum_insert ha] using large
    have b := (clipped_le u w).trans (le_of_not_gt h)
    refine ⟨insert a u,Subset.rfl,?_⟩
    have e : mass (insert a u) (clipped w) = min |w a| 1 + mass u (clipped w) := by
      rw [mass,sum_insert ha,clipped,abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      rfl
    rw [e]
    refine ⟨?_,by linarith [min_le_right |w a| (1:ℝ)]⟩
    rcases le_total 1 |w a| with h1|h1
    · rw [min_eq_right h1]
      linarith [mass_nonneg u (clipped w)]
    have e' : mass u (clipped w) = mass u w := by
      refine sum_congr rfl fun i hi => ?_
      have le : |w i| ≤ mass u w := by
        simpa [mass] using mass_mono w (singleton_subset_iff.mpr hi)
      rw [clipped,min_eq_left (by linarith : |w i| ≤ 1),abs_abs]
    rw [e',min_eq_left h1]
    exact l

def coverCode (F : Set (Finset ℕ)) (w : ℕ → ℝ) :=
  rowCode (faceRows_pt F (show PointFinite {w} from fun i => ⟨|w i|,by simp⟩))

theorem coverCode_le {w : ℕ → ℝ} {t v : Finset ℕ} (ht : t ∈ F) (h : v ⊆ t) :
    mass v w ≤ (coverCode F w).val v := by
  have pt : PointFinite {w} := fun i => ⟨|w i|,by simp⟩
  have b := row_le (faceRows_pt F pt)
    (show (fun i => if i ∈ t then w i else 0) ∈ faceRows F {w} from
      ⟨t,ht,w,Set.mem_singleton _,rfl⟩) v
  rwa [masked_mass,inter_eq_left.mpr h] at b

theorem packet_supply {w : ℕ → ℝ} (a : Positive (coverCode F w)) :
    ∃ (s : ℕ → Finset ℕ) (ε : ℝ), 0 < ε ∧
      (∀ n, (s n : Set ℕ) ⊆ a.val ∧ (∀ i ∈ s n, n ≤ i) ∧ ε < mass (s n) (clipped w)) ∧
      (∀ n, mass (s n) (clipped w) ≤ 2 ∧ ∃ t ∈ F, s n ⊆ t) := by
  have pt : PointFinite {w} := fun i => ⟨|w i|,by simp⟩
  have bad : ¬ ExhRows (faceRows F {w}) a.val :=
    mt (exh_rowCode (faceRows_pt F pt) a.val).mpr a.property
  unfold ExhRows at bad
  push Not at bad
  obtain ⟨ε,p,h⟩ := bad
  have ex (n : ℕ) : ∃ v : Finset ℕ, ((v : Set ℕ) ⊆ a.val ∧ (∀ i ∈ v, n ≤ i) ∧
      min ε (1/2) < mass v (clipped w)) ∧ (mass v (clipped w) ≤ 2 ∧ ∃ t ∈ F, v ⊆ t) := by
    obtain ⟨u,sub,late,_,⟨t,ht,v,hv,rfl⟩,big⟩ := h n
    rw [Set.mem_singleton_iff.mp hv,masked_mass] at big
    obtain ⟨d,hd,b,b'⟩ := clip_packet (ε := min ε (1/2)) (by positivity)
      ((min_le_right _ _).trans_lt (by norm_num)) _ ((min_le_left _ _).trans_lt big)
    exact ⟨d,⟨fun _ hi => sub (mem_inter.mp (hd hi)).1,
      fun _ hi => late _ (mem_inter.mp (hd hi)).1,b⟩,b',t,ht,hd.trans inter_subset_right⟩
  choose s own other using ex
  exact ⟨s,_,by positivity,own,other⟩

theorem weighted_compatible (F : Set (Finset ℕ)) (w : ℕ → ℝ) :
    Compatible (coverCode F w) := by
  choose s ε pos own bd using (packet_supply (w := w) (F := F))
  refine ⟨s,fun a => ⟨clipped w,ε a,pos a,own a,⟨2,by norm_num,?_⟩,?_⟩⟩
  · rintro t (rfl | ⟨b,n,rfl⟩)
    · norm_num [mass]
    exact (bd b n).1
  intro r pr
  refine ⟨r,pr,0,?_⟩
  rintro t (rfl | ⟨b,n,rfl⟩) u sub _ le
  · rw [subset_empty.mp sub]
    simpa [mass] using pr.le
  obtain ⟨v,hv,h⟩ := (bd b n).2
  exact (clipped_le _ _).trans ((coverCode_le hv (sub.trans h)).trans le)

theorem weighted_rep (F : Set (Finset ℕ)) (w : ℕ → ℝ) :
    ByNoCopy {A | ExhRows (faceRows F {w}) A} := by
  have e := exh_rowCode (faceRows_pt F (show PointFinite {w} from fun i => ⟨|w i|,by simp⟩))
  exact (characterization (φ := coverCode F w) (fun A => (e A).symm)).mpr (weighted_compatible _ _)

end Packets
end
end InfiniteFamilies.Coordinate
