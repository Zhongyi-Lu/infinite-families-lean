import InfiniteFamilies.HistoryGrid

/-! The expected sum along a path equals the sum of the expected
success charges. This identity needs no independence theorem. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def record (x : ℕ → ℝ) (h : Finset ℕ) := ∑ i ∈ h, x i

def income (n : ℕ) (x : ℕ → ℝ) :=
  law n fun h => mean n fun j => rate n j * x (node n h j)

theorem expected_sum (n : ℕ) (x : ℕ → ℝ) :
    law n (record x) = ∑ i ∈ range n, income i x := by
  induction n with
  | zero => simp [law,record]
  | succ n ih =>
    rw [law,sum_range_succ,← ih,income,← law_add]
    apply law_eq
    intro h a
    have eq (j) : record x (insert (node n h j) h) = x (node n h j) + record x h :=
      sum_insert (fresh a j)
    have lin (j) : rate n j * record x (insert (node n h j) h) +
        (1-rate n j) * record x h = record x h + rate n j * x (node n h j) := by
      rw [eq]
      ring
    simp_rw [step,lin,mean_add,mean_const]

def marked (g : ℕ → ℝ) (i : ℕ) := rate (level i) (label i) ≤ mark g (level i)
def ticks (g : ℕ → ℝ) (i : ℕ) : ℝ := if marked g i then 1 else 0
def clean (g : ℕ → ℝ) (h : Finset ℕ) := ∀ i ∈ h, ¬ marked g i
def live (g : ℕ → ℝ) (h : Finset ℕ) : ℝ := if clean g h then 1 else 0

theorem live_plus (g : ℕ → ℝ) (h : Finset ℕ) :
    1 ≤ live g h + record (ticks g) h := by
  have nn (i) : 0 ≤ ticks g i := by unfold ticks; split <;> simp
  unfold live record
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => nn i)
  next c =>
    unfold clean at c
    push Not at c
    obtain ⟨i,hi,b⟩ := c
    rw [zero_add]
    exact (show 1 ≤ ticks g i by simp [ticks,b]).trans
      (single_le_sum (f := ticks g) (fun j _ => nn j) hi)

theorem Unit.live_bound (p : Unit g) (n) : 1/2 ≤ law n (live g) := by
  have ub (i) : income i (ticks g) ≤ (mark g i)^2 := by
    have pm : 0 ≤ mark g i := add_nonneg (by have := p.1 i; positivity) (by positivity)
    have e (h j) : ticks g (node i h j) = flag i (mark g i) j := by
      simp [ticks,flag,marked,level_node,label_node]
    simp_rw [income,e,law_const]
    exact success_upper _ pm
  have le : law n (record (ticks g)) ≤ 1/2 := by
    rw [expected_sum]
    exact (sum_le_sum fun i _ => ub i).trans (p.mark_cost _)
  have e : law n (fun _ => 1) ≤ law n (fun h => live g h + record (ticks g) h) :=
    law_mono fun h _ => live_plus _ _
  rw [law_const,law_add] at e
  linarith

def first (g : ℕ → ℝ) (N : ℕ) : Set ℕ :=
  {i | ∃ n < N, ∃ h ∈ states n, ∃ j ∈ range (size n),
    i = node n h j ∧ clean g h ∧ marked g i}

theorem first_iff (a : h ∈ states n) (b : j ∈ range (size n)) :
    node n h j ∈ first g N ↔ n < N ∧ clean g h ∧ rate n j ≤ mark g n := by
  have e : marked g (node n h j) ↔ rate n j ≤ mark g n := by
    simp [marked,level_node,label_node]
  constructor
  · rintro ⟨k,l,s,_,i,_,z,c,m⟩
    obtain ⟨rfl,rfl,rfl⟩ := node_inj z
    exact ⟨l,c,e.mp m⟩
  exact fun ⟨l,c,m⟩ => ⟨n,l,h,a,j,b,rfl,c,e.mpr m⟩

theorem first_marked (a : i ∈ first g N) : marked g i := by
  obtain ⟨_,_,_,_,_,_,_,_,m⟩ := a
  exact m

theorem first_unique (a : h ∈ states n) (g : ℕ → ℝ) (N : ℕ) :
    (h.filter (· ∈ first g N)).card ≤ 1 := by
  refine state_induction (C := fun h => (h.filter (· ∈ first g N)).card ≤ 1)
    (by simp) ?_ a
  intro k s j b l ih
  rw [filter_insert]
  split
  next u =>
    have c := ((first_iff b l).mp u).2.1
    have eq : s.filter (· ∈ first g N) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact c i (mem_filter.mp hi).1 (first_marked (mem_filter.mp hi).2)
    simp [eq]
  exact ih

end
end InfiniteFamilies.Coordinate.History
