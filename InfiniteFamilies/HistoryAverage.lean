import InfiniteFamilies.HistoryFaces

/-! Finite expectations of the marked history process. A label is
uniform, and the success probability increases with its rank. -/
namespace InfiniteFamilies.Coordinate.History
open Finset Filter Topology
open scoped Classical lp
noncomputable section
variable {s t h : Finset ℕ} {i j k n N : ℕ} {x g : ℕ → ℝ} {a b : ℝ}

def rate (n j : ℕ) : ℝ := (j+1:ℕ) / (size n:ℝ)

theorem sz (n) : 0 < (size n:ℝ) := by exact_mod_cast size_pos n

theorem rate_pos (n j) : 0 < rate n j := by
  have := sz n
  unfold rate
  positivity

theorem rate_le (h : j ∈ range (size n)) : rate n j ≤ 1 := by
  rw [rate,div_le_one (sz _)]
  exact_mod_cast mem_range.mp h

def mean (n : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range (size n), f j) / (size n:ℝ)

theorem mean_mono {f g : ℕ → ℝ} (h : ∀ j ∈ range (size n), f j ≤ g j) :
    mean n f ≤ mean n g := div_le_div_of_nonneg_right (sum_le_sum h) (sz n).le

theorem mean_const (n) (a : ℝ) : mean n (fun _ => a) = a := by
  rw [mean,sum_const,card_range,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (sz n).ne']

theorem mean_add (n) (f g : ℕ → ℝ) :
    mean n (fun j => f j + g j) = mean n f + mean n g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_mul (n) (a : ℝ) (f : ℕ → ℝ) :
    mean n (fun j => a * f j) = a * mean n f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_sum (n) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    mean n (fun j => ∑ k ∈ s, f k j) = ∑ k ∈ s, mean n (f k) := by
  unfold mean
  rw [sum_comm,sum_div]

def step (n : ℕ) (f : Finset ℕ → ℝ) (h : Finset ℕ) :=
  mean n fun j => rate n j * f (insert (node n h j) h) + (1 - rate n j) * f h

def law : ℕ → (Finset ℕ → ℝ) → ℝ
  | 0, f => f ∅
  | n+1, f => law n (step n f)

variable {f v : Finset ℕ → ℝ}

theorem law_mono (m : ∀ h ∈ states n, f h ≤ v h) : law n f ≤ law n v := by
  induction n generalizing f v with
  | zero => exact m _ (by simp [states])
  | succ n ih =>
    rw [law,law]
    refine ih (fun h a => mean_mono fun j b => ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (m _ (jump a b)) (rate_pos _ _).le)
      (mul_le_mul_of_nonneg_left (m _ (stay a)) (sub_nonneg.mpr (rate_le b)))

theorem law_eq (m : ∀ h ∈ states n, f h = v h) : law n f = law n v :=
  le_antisymm (law_mono fun h a => (m h a).le) (law_mono fun h a => (m h a).ge)

theorem law_const (n) (a : ℝ) : law n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [law]
    refine Eq.trans (law_eq fun h _ => ?_) ih
    unfold step
    simp_rw [show ∀ x : ℝ, x*a+(1-x)*a = a from fun _ => by ring,mean_const]

theorem law_add (n) (f v : Finset ℕ → ℝ) :
    law n (fun h => f h + v h) = law n f + law n v := by
  induction n generalizing f v with
  | zero => rfl
  | succ n ih =>
    rw [law,law,law,← ih]
    apply law_eq
    intro h _
    unfold step
    rw [← mean_add]
    exact congrArg (mean n) (funext fun j => by ring)

theorem law_mul (n) (a : ℝ) (f : Finset ℕ → ℝ) :
    law n (fun h => a * f h) = a * law n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [law,law,← ih]
    apply law_eq
    intro h _
    unfold step
    rw [← mean_mul]
    exact congrArg (mean n) (funext fun j => by ring)

theorem law_sum (n) (s : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    law n (fun h => ∑ k ∈ s, f k h) = ∑ k ∈ s, law n (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [law_const]
  | insert i s hi ih => simp_rw [sum_insert hi,law_add,ih]

def block (n) (x : ℕ → ℝ) := law n (fun h => mean n fun j => x (node n h j))

theorem block_add (n) (x y : ℕ → ℝ) :
    block n (fun i => x i + y i) = block n x + block n y := by
  simp_rw [block,mean_add,law_add]

theorem block_mul (n) (a : ℝ) (x : ℕ → ℝ) :
    block n (fun i => a * x i) = a * block n x := by
  simp_rw [block,mean_mul,law_mul]

theorem block_mono {y : ℕ → ℝ}
    (l : ∀ h ∈ states n, ∀ j ∈ range (size n), x (node n h j) ≤ y (node n h j)) :
    block n x ≤ block n y :=
  law_mono fun h m => mean_mono (l h m)

theorem block_const (n) (a : ℝ) : block n (fun _ => a) = a := by
  simp_rw [block,mean_const,law_const]

end
end InfiniteFamilies.Coordinate.History
