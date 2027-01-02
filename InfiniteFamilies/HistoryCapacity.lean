import InfiniteFamilies.HistoryLower

/-! Deterministic capacity estimate. Above the reciprocal capacity
there cannot be a full capacity of entries, even on a very long path. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def band (g : ℕ → ℝ) (k : ℕ) (i : ℕ) :=
  k ≤ level i ∧ rate (level i) (label i) ≤ 2^k * g (level i)

def toll (g : ℕ → ℝ) (k i : ℕ) : ℝ := if band g k i then 1 else 0

def gain (g : ℕ → ℝ) (k : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  toll g k i * |x i|

theorem capacity (hx : Below family x 1) (a : h ∈ states n) (g : ℕ → ℝ) (k : ℕ) :
    record (gain g k x) h ≤ 1 + ((4:ℝ)^k)⁻¹ * record (toll g k) h := by
  let s := h.filter (band g k)
  let B := (4:ℝ)^k
  have p : 0 < B := by unfold B; positivity
  let t := s.filter (fun i => B⁻¹ < |x i|)
  have ts : t ⊆ s := filter_subset _ _
  have face (u : Finset ℕ) (sub : u ⊆ s) (small : u.card ≤ 4^k) : u ∈ family := by
    refine Or.inr ⟨⟨_,h,a,sub.trans (filter_subset _ _)⟩,fun i hi => small.trans ?_⟩
    have l : k ≤ level i := (mem_filter.mp (sub hi)).2.1
    exact Nat.pow_le_pow_right (by decide) l
  have ct : t.card ≤ 4^k := by
    by_contra! large
    obtain ⟨u,sub,e⟩ := exists_subset_card_eq large.le
    have big : (∑ _i ∈ u, B⁻¹) < mass u x := by
      have ne : u.Nonempty := card_pos.mp (by rw [e]; positivity)
      exact sum_lt_sum_of_nonempty ne fun i hi => (mem_filter.mp (sub hi)).2
    rw [sum_const,nsmul_eq_mul,e,Nat.cast_pow,Nat.cast_ofNat,
      show (4:ℝ)^k * B⁻¹ = 1 from mul_inv_cancel₀ p.ne'] at big
    exact big.not_ge (hx _ (face _ (sub.trans ts) e.le))
  have small : mass (s \ t) x ≤ B⁻¹ * (s.card:ℝ) := by
    have e : mass (s \ t) x ≤ ∑ _i ∈ s \ t, B⁻¹ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨m,l⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun g => l (mem_filter.mpr ⟨m,g⟩)
    rw [sum_const,nsmul_eq_mul,mul_comm] at e
    exact e.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (inv_nonneg.mpr p.le))
  have v : record (gain g k x) h = mass s x := by
    simp [record,gain,toll,s,mass,sum_filter,ite_mul]
  have w : record (toll g k) h = (s.card:ℝ) := by simp [record,toll,s]
  have split : mass (s \ t) x + mass t x = mass s x := sum_sdiff ts
  rw [v,w,← split,add_comm (mass _ _)]
  exact add_le_add (hx _ (face _ ts ct)) small

theorem expected_toll (p : Unit g) (n k) :
    income n (toll g k) ≤ (4:ℝ)^k * (g n)^2 := by
  have nn := p.1 n
  by_cases e : k ≤ n
  · have eq (s j) : toll g k (node n s j) = flag n (2^k*g n) j := by
      simp [toll,band,level_node,label_node,e,flag]
    simp_rw [income,eq,law_const]
    apply (success_upper n (by positivity)).trans_eq
    rw [mul_pow,← pow_mul, mul_comm k, pow_mul]
    norm_num
  simp [income,toll,band,level_node,e,mean,law_const]
  positivity

theorem gain_sum (hx : Below family x 1) (p : Unit g) (N k : ℕ) :
    ∑ n ∈ range N, income n (gain g k x) ≤ 2 := by
  rw [← expected_sum]
  apply le_trans (law_mono fun h a => capacity hx a g k)
  rw [law_add,law_const,law_mul,expected_sum]
  have le := sum_le_sum (s := range N) (fun i _ => expected_toll p i k)
  rw [← mul_sum] at le
  have d : ∑ i ∈ range N, income i (toll g k) ≤ (4:ℝ)^k :=
    le.trans (mul_le_of_le_one_right (by positivity) (p.2 _))
  have b := mul_le_mul_of_nonneg_left d (show 0 ≤ ((4:ℝ)^k)⁻¹ by positivity)
  rw [inv_mul_cancel₀ (by positivity)] at b
  linarith

end
end InfiniteFamilies.Coordinate.History
