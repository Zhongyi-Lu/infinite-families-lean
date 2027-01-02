import InfiniteFamilies.CoordinateSpace

/-!
An elementary, quantitative form of the obstruction to embedding c₀
in ℓ₁. The proof uses two almost-maximizers and changes one sign.
It needs no previously formalized weak compactness results.
-/

namespace InfiniteFamilies.Coordinate
open Finset

variable {α : Type*} {T : (ℕ → ℝ) → α → ℝ} {B : ℝ}

private def Box (a : ℕ → ℝ) : Prop :=
  SupLE a 1 ∧ ∃ N : ℕ, ∀ j ≥ N, a j = 0

private def e (n : ℕ) : ℕ → ℝ := fun i => if i = n then 1 else 0

private theorem box_zero : Box (fun _ => 0) :=
  ⟨fun _ => by simp,0,fun _ _ => rfl⟩

private theorem Box.null {a : ℕ → ℝ} (h : Box a) : NullSeq a := by
  obtain ⟨N,hN⟩ := h.2
  exact fun _ hε => ⟨N,fun i hi => by rw [hN i hi,abs_zero]; exact hε.le⟩

private theorem box_e (n : ℕ) : Box (e n) := by
  refine ⟨fun i => ?_,n+1,fun i hi => ite_eq_right (by omega)⟩
  unfold e
  split <;> simp

private theorem Box.bump {a : ℕ → ℝ} (ha : Box a) {n : ℕ} (hn : a n = 0)
    {c : ℝ} (hc : |c| ≤ 1) : Box (fun j => a j + c * e n j) := by
  obtain ⟨N,hN⟩ := ha.2
  constructor
  · intro i
    by_cases hi : i = n
    · subst i
      simpa [hn,e] using hc
    · simpa [e,hi] using ha.1 i
  · refine ⟨max N (n+1),fun i hi => ?_⟩
    simp [hN i (by omega),e,show i ≠ n by omega]

private theorem changed (lin : LinearOn NullSeq T) {a : ℕ → ℝ} (h : Box a)
    (n : ℕ) (c : ℝ) (i : α) :
    T (fun j => a j + c * e n j) i = T a i + c * T (e n) i := by
  have nul : NullSeq (fun j => c * e n j) := by
    intro ε he
    exact ⟨n+1,fun i hi => by simpa [e,show i ≠ n by omega] using he.le⟩
  rw [lin.1 _ _ h.null nul,lin.2 _ _ (box_e n).null]

private theorem almost_top {V : Set ℝ} (ne : V.Nonempty) (bd : BddAbove V)
    {δ : ℝ} (pos : 0 < δ) : ∃ z ∈ V, ∀ y ∈ V, y ≤ z + δ := by
  obtain ⟨z,hz,lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup V) pos)
  exact ⟨z,hz,fun _ hy => (le_csSup bd hy).trans (by linarith)⟩

private theorem small_at (lin : LinearOn NullSeq T)
    (bd : ∀ a, Box a → ∀ i, |T a i| ≤ B) (i : α)
    {δ : ℝ} (pos : 0 < δ) : ∃ N, ∀ n ≥ N, |T (e n) i| ≤ δ := by
  let V : Set ℝ := {z | ∃ a, Box a ∧ T a i = z}
  have b : BddAbove V := by
    refine ⟨B,?_⟩
    rintro _ ⟨a,h,rfl⟩
    exact (le_abs_self _).trans (bd a h i)
  obtain ⟨_,⟨a,ha,rfl⟩,top⟩ := almost_top (V := V) ⟨_,_,box_zero,rfl⟩ b pos
  obtain ⟨N,hN⟩ := ha.2
  refine ⟨N,fun n hn => ?_⟩
  have test (c : ℝ) (hc : |c| ≤ 1) : T a i + c * T (e n) i ≤ T a i + δ :=
    top _ ⟨_,ha.bump (hN n hn) hc,changed lin ha n c i⟩
  rw [abs_le]
  constructor <;> linarith [test 1 (by simp), test (-1) (by simp)]

private theorem small_on (lin : LinearOn NullSeq T)
    (bd : ∀ a, Box a → ∀ i, |T a i| ≤ B) (s : Finset α) :
    ∃ N, ∀ n ≥ N, mass s (T (e n)) ≤ 1/4 := by
  let δ : ℝ := (1/4)/(s.card+1 : ℝ)
  have pos : 0 < δ := by unfold δ; positivity
  have aux (d : Finset α) : ∃ N, ∀ n ≥ N, ∀ i ∈ d, |T (e n) i| ≤ δ := by
    classical
    induction d using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i d _ ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := small_at lin bd i pos
      refine ⟨max N M,fun n hn j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | h
      · exact hM n (by omega)
      · exact hN n (by omega) j h
  obtain ⟨N,hN⟩ := aux s
  refine ⟨N,fun n hn => (mass_le_card (hN n hn)).trans ?_⟩
  have eq : (s.card+1 : ℝ)*δ = 1/4 := mul_div_cancel₀ _ (by positivity)
  linarith

private theorem both_signs (lin : LinearOn NullSeq T) {a : ℕ → ℝ} (ha : Box a)
    (n : ℕ) (s : Finset α) (x : α → ℝ) (hx : x = T a ∨ x = T (e n)) :
    mass s x + mass s x ≤ mass s (T (fun j => a j + 1 * e n j)) +
      mass s (T (fun j => a j + (-1) * e n j)) := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [changed lin ha,changed lin ha,one_mul,neg_one_mul,← sub_eq_add_neg]
  rcases hx with rfl | rfl
  · have h := abs_add_le (T a i + T (e n) i) (T a i - T (e n) i)
    rwa [add_add_sub_cancel, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      two_mul] at h
  · have h := abs_sub (T a i + T (e n) i) (T a i - T (e n) i)
    rwa [show T a i + T (e n) i - (T a i - T (e n) i) = 2 * T (e n) i by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),two_mul] at h

/-- No normalized embedding admits a common bound on the total variation
of all finitely supported inputs in the unit ball. -/
theorem no_total_bound {F : Set (Finset α)} {H : Set α} {C : ℝ}
    (emb : Embeds F H C T)
    (bd : ∀ a, SupLE a 1 → NullSeq a → ∀ s, mass s (T a) ≤ B) : False := by
  classical
  have ctrl : ∀ a, Box a → ∀ s, mass s (T a) ≤ B := fun a h => bd a h.1 h.null
  let V : Set ℝ := {z | ∃ a, Box a ∧ ∃ s, mass s (T a) = z}
  have b : BddAbove V := by
    refine ⟨B,?_⟩
    rintro _ ⟨a,h,s,rfl⟩
    exact ctrl a h s
  obtain ⟨_,⟨a,ha,s,rfl⟩,top⟩ :=
    almost_top (V := V) ⟨_,_,box_zero,∅,rfl⟩ b (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨M,hM⟩ := small_on emb.1 (B := B)
    (fun a h i => by simpa [mass] using ctrl a h {i}) s
  obtain ⟨N,hN⟩ := ha.2
  let n := max N M
  have late := hN n (le_max_left _ _)
  have tiny := hM n (le_max_right _ _)
  have low : Below F (T (e n)) (1/2) := by
    intro t _
    have test (c : ℝ) (hc : |c| ≤ 1) :
        mass s (T (fun j => a j + c * e n j)) +
          mass (t \ s) (T (fun j => a j + c * e n j)) ≤ mass s (T a) + 1/4 := by
      rw [← mass_union disjoint_sdiff]
      exact top _ ⟨_,ha.bump late hc,_,rfl⟩
    have sgn := both_signs emb.1 ha n s _ (Or.inl rfl)
    have sgn' := both_signs emb.1 ha n (t \ s) _ (Or.inr rfl)
    have sm := (mass_mono (T (e n)) (inter_subset_right (s₁ := t) (s₂ := s))).trans tiny
    linarith [test 1 (by simp),test (-1) (by simp), mass_split t s (T (e n))]
  have impossible := emb.2.2.2 _ (box_e n).null _ low n
  norm_num [e] at impossible

/-- Disjoint coordinate tests on different columns can be added by
choosing one sign at a time. No simultaneous alignment is needed. -/
private theorem signs {T : (ℕ → ℝ) → ℕ → ℝ} (lin : LinearOn NullSeq T)
    (q : ℕ → ℕ) (inc : StrictMono q) (t : ℕ → Finset ℕ)
    (sep : ∀ i j, i < j → Disjoint (t i) (t j)) (n : ℕ) :
    ∃ a, Box a ∧ (∀ k ≥ q n, a k = 0) ∧
      ∑ j ∈ range n, mass (t j) (T (e (q j))) ≤
        mass ((range n).biUnion t) (T a) := by
  induction n with
  | zero => exact ⟨_,box_zero,fun _ _ => rfl,by simp [mass]⟩
  | succ n ih =>
    obtain ⟨a,ha,stop,lo⟩ := ih
    have dis : Disjoint ((range n).biUnion t) (t n) :=
      disjoint_left.mpr fun _ h h' => by
        obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (sep _ _ (mem_range.mp hj)) hx h'
    let z (c : ℝ) := fun i => a i + c * e (q n) i
    have high : ∃ c : ℝ, |c| ≤ 1 ∧
        mass ((range n).biUnion t) (T a) + mass (t n) (T (e (q n))) ≤
        mass ((range n).biUnion t) (T (z c)) + mass (t n) (T (z c)) := by
      have first := both_signs lin ha (q n) ((range n).biUnion t) _ (Or.inl rfl)
      have last := both_signs lin ha (q n) (t n) _ (Or.inr rfl)
      by_contra! bad
      have l := bad 1 (by simp)
      have r := bad (-1) (by simp)
      unfold z at l r
      linarith
    obtain ⟨c,hc,le⟩ := high
    refine ⟨z c,ha.bump (stop _ le_rfl) hc,?_,?_⟩
    · intro k hk
      have lt := (inc n.lt_succ_self).trans_le hk
      simp [z,stop _ lt.le,e,lt.ne']
    · have h : (range (n+1)).biUnion t = (range n).biUnion t ∪ t n := by
        ext x
        simp only [range_add_one,mem_biUnion,mem_insert,mem_union]
        grind
      rw [sum_range_succ,h,mass_union dis]
      exact (add_le_add_left lo _).trans le

/-- Every copy admits a sequence of disjoint norming faces and
corresponding weights with a uniform sum bound on each test. -/
theorem disjoint_columns {F : Set (Finset ℕ)} {H : Set ℕ} (full : FullCover F)
    (copy : ContainsC0 F H) :
    ∃ (C : ℝ) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ), 0 < C ∧
      (∀ n, s n ∈ F ∧ (s n : Set ℕ) ⊆ H ∧ 1/2 < mass (s n) (w n)) ∧
      (∀ i j, i < j → ∀ x ∈ s i, ∀ y ∈ s j, x < y) ∧
      ∀ t ∈ F, ∀ n, ∑ j ∈ range n, mass (t ∩ s j) (w j) ≤ C := by
  classical
  obtain ⟨C,pos,T,emb⟩ := copy
  have bd (a) (ha : Box a) : Below F (T a) C := by
    simpa using emb.2.2.1 _ ha.null 1 ha.1
  have pick (m : ℕ) : ∃ (q : ℕ) (s : Finset ℕ), m ≤ q ∧ (∀ i ∈ s, m ≤ i) ∧
      s ∈ F ∧ (s : Set ℕ) ⊆ H ∧ 1/2 < mass s (T (e q)) := by
    obtain ⟨N,small⟩ := small_on emb.1 (B := C)
      (fun a h i => by simpa [mass] using bd a h _ (full.1 i)) (range m)
    let q := max m N
    have huge : ¬ Below F (T (e q)) (3/4) := by
      intro bad
      have h := emb.2.2.2 _ (box_e q).null _ bad q
      norm_num [e] at h
    unfold Below at huge
    push Not at huge
    obtain ⟨t,ht,gt⟩ := huge
    let s := (t \ range m).filter (· ∈ H)
    have eq : mass s (T (e q)) = mass (t \ range m) (T (e q)) := by
      refine sum_subset (filter_subset _ _) fun i hi out => ?_
      have ni : i ∉ H := fun h => out (mem_filter.mpr ⟨hi,h⟩)
      simp [(emb.2.1 _ (box_e q).null).1 i ni]
    refine ⟨q,s,le_max_left _ _,fun i hi => le_of_not_gt fun lt =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_range.mpr lt),
      full.2 _ ht _ ((filter_subset _ _).trans sdiff_subset),fun _ hi => (mem_filter.mp hi).2,?_⟩
    have le := (mass_mono (T (e q)) (inter_subset_right (s₁ := t) (s₂ := range m))).trans
      (small q (le_max_right _ _))
    linarith [mass_split t (range m) (T (e q))]
  choose a b ok using pick
  let m : ℕ → ℕ := Nat.rec 0 fun _ k => max (a k) ((b k).sup id) + 1
  have step (j) : m (j+1) = max (a (m j)) ((b (m j)).sup id) + 1 := rfl
  have after (j) : a (m j) < m (j+1) := by rw [step]; omega
  have mono : Monotone m := monotone_nat_of_le_succ fun j =>
    (ok (m j)).1.trans (after j).le
  let q := fun j => a (m j)
  let s := fun j => b (m j)
  have inc : StrictMono q := strictMono_nat_of_lt_succ fun j =>
    (after j).trans_le (ok _).1
  have sep (i j : ℕ) (lt : i < j) (x) (hx : x ∈ s i) (y) (hy : y ∈ s j) : x < y := by
    apply lt_of_lt_of_le _ ((mono lt).trans ((ok _).2.1 _ hy))
    rw [step]
    exact Nat.lt_succ_of_le ((le_sup (f := id) hx).trans (le_max_right _ _))
  refine ⟨C,s,fun j => T (e (q j)),pos,fun j => (ok _).2.2,sep,?_⟩
  intro t ht n
  obtain ⟨v,hv,_,lo⟩ := signs emb.1 q inc (fun j => t ∩ s j)
    (fun i j lt => disjoint_left.mpr fun x hx hy =>
      (sep i j lt x (mem_inter.mp hx).2 x (mem_inter.mp hy).2).false) n
  exact lo.trans ((mass_mono _ (biUnion_subset.mpr fun _ _ => inter_subset_left)).trans
    (bd v hv t ht))

end InfiniteFamilies.Coordinate
