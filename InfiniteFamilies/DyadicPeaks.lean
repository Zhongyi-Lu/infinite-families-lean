import InfiniteFamilies.SingleSeries
import InfiniteFamilies.LateAverages

/-! On a compact family of density-zero sets, any finite menu of blocks
per level admits late convex averages of its maxima, uniformly small. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Crossing
open Density
variable {F : Set (Finset ℕ)} {w : ℕ → ℝ} {A : Set ℕ}

theorem dyadic_card (j : ℕ) : (dyadic j).card = 2^j := by
  rw [dyadic,Nat.card_Ico,pow_succ]
  omega

def share (j : ℕ) (A : Set ℕ) : ℝ := (((dyadic j).filter (· ∈ A)).card : ℝ) / 2^j

theorem share_bounds (j : ℕ) (A : Set ℕ) : 0 ≤ share j A ∧ share j A ≤ 1 := by
  have h := card_le_card (filter_subset (· ∈ A) (dyadic j))
  rw [dyadic_card] at h
  unfold share
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast h

private theorem cont_share (K : Set Branch) (j : ℕ) :
    Continuous (fun x : K => share j (bits x.val)) := by
  have eq (x : K) : share j (bits x.val) =
      (∑ i ∈ dyadic j, if x.val i = true then (1:ℝ) else 0) / 2^j := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold share
    congr 3
    ext i
    rw [mem_filter,mem_filter]
    rfl
  simp_rw [eq]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun v : Bool => if v = true then (1:ℝ) else 0) :=
    continuous_of_discreteTopology
  exact h.comp ((continuous_apply i).comp continuous_subtypeVal)

def menu (d : ℕ → Finset ℕ) (i : ℕ) (A : Set ℕ) : ℝ :=
  (insert i (d i)).sup' (insert_nonempty _ _) fun j => share j A

theorem share_le_menu {d : ℕ → Finset ℕ} {i j : ℕ} (h : j ∈ d i) (A : Set ℕ) :
    share j A ≤ menu d i A :=
  le_sup' (fun j => share j A) (mem_insert_of_mem h)

theorem menu_pos (d : ℕ → Finset ℕ) (i : ℕ) (A : Set ℕ) : 0 ≤ menu d i A :=
  (share_bounds i A).1.trans (le_sup' (fun j => share j A) (mem_insert_self _ _))

private def menuMap (K : Set Branch) (L : ℕ → Finset ℕ) (i : ℕ) : C(K,ℝ) where
  toFun x := menu L i (bits x.val)
  continuous_toFun := Continuous.finset_sup'_apply
    (f := fun k (x : K) => share k (bits x.val))
    (insert_nonempty _ _) (fun _ _ => cont_share _ _)

theorem menu_zero (L : ℕ → Finset ℕ) (late : ∀ i, ∀ j ∈ L i, i ≤ j) (z : ZeroDensity A) :
    Tendsto (fun i => menu L i A) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  obtain ⟨N,d⟩ := zero_small z (ε/2) (half_pos pe)
  refine eventually_atTop.2 ⟨N,fun i hi => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (menu_pos _ _ _)]
  refine lt_of_le_of_lt (sup'_le _ _ ?_) (half_lt_self pe)
  intro k hk
  have le : i ≤ k := (mem_insert.mp hk).elim (fun e => e.ge) (late i k)
  have h := d k (hi.trans le) _ (Set.mem_singleton _)
  rwa [mass,sum_const,nsmul_eq_mul,abs_of_pos (by positivity),← div_eq_mul_inv] at h

theorem menu_averages (hf : FullCover F) (z : ∀ A, ¬ HasCopy hf A → ZeroDensity A)
    (L : ℕ → Finset ℕ) (late : ∀ i, ∀ j ∈ L i, i ≤ j) (N : ℕ) {ε : ℝ} (pe : 0 < ε) :
    ∃ (s : Finset ℕ) (b : ℕ → ℝ), (∀ i ∈ s, N ≤ i) ∧
      (∀ i ∈ s, 0 ≤ b i) ∧ ∑ i ∈ s, b i = 1 ∧
        ∀ t ∈ F, ∑ i ∈ s, b i * menu L i (t : Set ℕ) ≤ ε := by
  let K := closure (plot F)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have bd (i) (x : K) : |menuMap K L i x| ≤ 1 := by
    change |menu _ _ _| ≤ 1
    rw [abs_of_nonneg (menu_pos _ _ _)]
    exact sup'_le _ _ fun _ _ => (share_bounds _ _).2
  obtain ⟨s,b,late,pos,one,av⟩ := late_averages (menuMap K L) bd
    (fun x => menu_zero L late (z _ (closed_no_copy hf x.property))) N pe
  refine ⟨s,b,late,pos,one,fun t ht => ?_⟩
  have mem : (t : Set ℕ).boolIndicator ∈ K :=
    subset_closure ⟨t,ht,bits_indicator _⟩
  have h := av ⟨_,mem⟩
  change ∑ i ∈ s, b i * menu L i (bits (t : Set ℕ).boolIndicator) ≤ ε at h
  rwa [bits_indicator] at h

end Crossing

end
end InfiniteFamilies.Coordinate
