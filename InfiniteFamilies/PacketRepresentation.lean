import InfiniteFamilies.PacketEstimate

/-! A simultaneous finite-test characterization for any exhaustion code.
No nonpathology or preselected test family is assumed. -/

namespace InfiniteFamilies.Coordinate
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Packets
variable {φ : SubmeasureCode} {K F : Set (Finset ℕ)} {A : Set ℕ} {x : ℕ → ℝ}

theorem not_tight_of_control (empty : ∅ ∈ K) (ac : Controlled φ K x)
    (s : ℕ → Finset ℕ) (mem : ∀ n, s n ∈ K) {ε : ℝ} (pos : 0 < ε)
    (data : ∀ n, (s n : Set ℕ) ⊆ A ∧ (∀ i ∈ s n, n ≤ i) ∧ ε < mass (s n) x) :
    ¬ Tight (cover φ K) A := by
  obtain ⟨f,inc,ready⟩ := sparse_selection ac s (fun n => (data n).2.1)
  let B := {i | ∃ n, i ∈ s (f n)}
  obtain ⟨C,pc,b⟩ := ac.1
  have bd (t) (ht : t ∈ cover φ K) (_ : (t : Set ℕ) ⊆ A) :
      mass t (B.indicator x) ≤ 3*C + 3*tolerance 0 := by
    rw [mask]
    apply peel empty (fun n => mem (f n)) ready _ ((cover_full φ empty).2 _ ht _
      (filter_subset _ _)) 0 _ C pc.le
    · exact fun v hv u _ sub => (mass_mono _ sub).trans (b v hv)
    · intro i hi
      obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
      exact ⟨k,Nat.zero_le _,hk⟩
  intro tight
  obtain ⟨d,h⟩ := tight _ _ bd ε pos
  let n := d.sup id + 1
  have dis : Disjoint (s (f n)) d := disjoint_left.mpr fun i hi hd =>
    (Nat.not_succ_le_self _) (((inc n).trans ((data _).2.1 _ hi)).trans
      (le_sup (f := id) hd))
  have le := h _ (extends_packets (mem (f n))) (data _).1 dis
  rw [mask_eq (fun i hi => (show i ∈ B from ⟨n,hi⟩))] at le
  exact (data _).2.2.not_ge le

theorem Compatible.represent (c : Compatible φ) : ByNoCopy {A | ExhCode φ A} := by
  obtain ⟨s,h⟩ := c
  let K := insert ∅ {t | ∃ b n, t = s b n}
  have empty : ∅ ∈ K := Set.mem_insert _ _
  refine ⟨cover φ K,cover_full _ empty,fun A => ?_⟩
  rw [← contains_iff,← tight_iff (cover_full _ empty)]
  refine ⟨fun a => tight_on_small empty a,fun tight => ?_⟩
  by_contra bad
  let a : Positive φ := ⟨A,bad⟩
  obtain ⟨x,ε,pos,data,ac⟩ := h a
  exact not_tight_of_control empty ac (s a) (fun n => Or.inr ⟨a,n,rfl⟩) pos data tight

theorem packet_iff (φ : SubmeasureCode) :
    ByNoCopy {A | ExhCode φ A} ↔ Compatible φ :=
  ⟨compatible_of_rep,Compatible.represent⟩

theorem characterization {I : Set (Set ℕ)} (eq : ∀ A, A ∈ I ↔ ExhCode φ A) :
    ByNoCopy I ↔ Compatible φ := by
  rw [show I = {A | ExhCode φ A} from Set.ext eq]
  exact packet_iff φ

theorem independent {ψ : SubmeasureCode} (h : ∀ A, ExhCode φ A ↔ ExhCode ψ A) :
    Compatible φ ↔ Compatible ψ := by
  rw [← packet_iff,← packet_iff,show {A | ExhCode φ A} = {A | ExhCode ψ A} from Set.ext h]

end Packets
end
end InfiniteFamilies.Coordinate
