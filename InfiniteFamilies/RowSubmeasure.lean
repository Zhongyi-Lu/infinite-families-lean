import InfiniteFamilies.MeasureExhaustion

/-! Finite-set presentations for arbitrary pointwise bounded families
of charges. No choice of an extremal measure is needed. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {W : Set (ℕ → ℝ)} {F : Set (Finset ℕ)} {A : Set ℕ}

def values (W : Set (ℕ → ℝ)) (s : Finset ℕ) : Set ℝ :=
  insert 0 ((fun w => mass s w) '' W)

theorem values_bound (pt : PointFinite W) (s : Finset ℕ) : BddAbove (values W s) := by
  choose b hb using pt
  refine ⟨∑ i ∈ s, |b i|,?_⟩
  rintro _ (rfl | ⟨w,hw,rfl⟩)
  · exact sum_nonneg fun _ _ => abs_nonneg _
  exact sum_le_sum fun i _ => (hb i w hw).trans (le_abs_self _)

theorem row_le (pt : PointFinite W) {w} (hw : w ∈ W) (s : Finset ℕ) :
    mass s w ≤ sSup (values W s) :=
  le_csSup (values_bound pt s) (Or.inr ⟨_,hw,rfl⟩)

theorem values_nonneg (pt : PointFinite W) (s : Finset ℕ) :
    0 ≤ sSup (values W s) :=
  le_csSup (values_bound pt s) (Or.inl rfl)

theorem values_le {b : ℝ} {s : Finset ℕ} (p : 0 ≤ b)
    (bd : ∀ w ∈ W, mass s w ≤ b) : sSup (values W s) ≤ b := by
  apply csSup_le (show (values W s).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl | ⟨w,hw,rfl⟩)
  · exact p
  exact bd w hw

def rowCode (pt : PointFinite W) : SubmeasureCode where
  val := fun s => sSup (values W s)
  zero := le_antisymm (values_le le_rfl (fun _ _ => by simp [mass])) (values_nonneg pt _)
  mono := fun {s t} sub => values_le (values_nonneg pt _) fun w hw =>
    (mass_mono _ sub).trans (row_le pt hw t)
  union := by
    intro s t
    refine values_le (add_nonneg (values_nonneg pt _) (values_nonneg pt _)) fun w hw => ?_
    have e : mass (s ∪ t) w + mass (s ∩ t) w = mass s w + mass t w := sum_union_inter
    linarith [row_le pt hw s,row_le pt hw t,mass_nonneg (s ∩ t) w]

theorem exh_rowCode (pt : PointFinite W) (A : Set ℕ) :
    ExhCode (rowCode pt) A ↔ ExhRows W A := by
  constructor
  · intro h ε pos
    obtain ⟨N,ok⟩ := h ε pos
    exact ⟨N,fun s sub late _ hw => (row_le pt hw s).trans (ok s sub late)⟩
  · intro h ε pos
    obtain ⟨N,ok⟩ := h ε pos
    exact ⟨N,fun s sub late => values_le pos.le (ok s sub late)⟩

def faceRows (F : Set (Finset ℕ)) (W : Set (ℕ → ℝ)) : Set (ℕ → ℝ) :=
  {v | ∃ t ∈ F, ∃ w ∈ W, v = fun i => if i ∈ t then w i else 0}

theorem faceRows_pt (F : Set (Finset ℕ)) (pt : PointFinite W) : PointFinite (faceRows F W) := by
  intro i
  obtain ⟨b,bd⟩ := pt i
  refine ⟨|b|,?_⟩
  rintro _ ⟨t,_,w,hw,rfl⟩
  dsimp only
  split
  · exact (bd _ hw).trans (le_abs_self _)
  · simp

theorem masked_mass (s t : Finset ℕ) (w : ℕ → ℝ) :
    mass s (fun i => if i ∈ t then w i else 0) = mass (s ∩ t) w := by
  rw [show s ∩ t = s.filter (· ∈ t) by ext; simp,mass,mass,sum_filter]
  exact sum_congr rfl fun _ _ => by split <;> simp

end
end InfiniteFamilies.Coordinate
