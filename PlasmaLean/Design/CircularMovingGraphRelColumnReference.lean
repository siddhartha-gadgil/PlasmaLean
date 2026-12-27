/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCeiling

/-! # Positive planar lifetime uniformly over spatial and scattering resolutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

def life (q : Fin 6 → ℝ) (T P L C : ℝ) := min T ((L-P)/(1+‖q‖*C))

theorem life_pos {q : Fin 6 → ℝ} {T P L C : ℝ} (pt : 0 < T) (lp : P < L) (pc : 0 ≤ C) :
    0 < life q T P L C := lt_min pt (div_pos (sub_pos.mpr lp) (by positivity))

theorem Stop.lower {q : Fin 6 → ℝ} {D : Field} {b T P L S C : ℝ}
    (w : Stop q D b P T L S) (c : 0 ≤ C)
    (s : ∀ t ∈ Icc 0 S, ∀ x ∈ closedBall (0:Space) b, ‖D.val t x‖ ≤ C) :
    life q T P L C ≤ S := by
  rcases w.endpt with h|h
  · have v : (∫ t in (0:ℝ)..S, ‖q‖ * peak D b t) ≤ ∫ _ in (0:ℝ)..S, ‖q‖ * C :=
      intervalIntegral.integral_mono_on w.pos.le
        (((peak_cont D b).const_mul ‖q‖).intervalIntegrable _ _)
        intervalIntegrable_const (fun t ht =>
          mul_le_mul_of_nonneg_left (peak_bound D c (s t ht)) (norm_nonneg _))
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at v
    rw [budget] at h
    exact (min_le_right _ _).trans ((div_le_iff₀ (by positivity : 0 < 1+‖q‖*C)).mpr
      (by linarith [w.pos]))
  exact (min_le_left _ _).trans h.1.ge

variable {q : Fin 6 → ℝ} {T ρ M N P R W b Z D L : ℝ}
    {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r : Seed q}

theorem ceiling_nonneg (q : Fin 6 → ℝ) (L : ℝ)
    (a : 0 ≤ M) (g : 0 ≤ N) (d : 0 ≤ D) (t : 0 ≤ T) : 0 ≤ ceiling q M N D L T := by
  have c := CapLocal.ceiling_pos q (add_nonneg a (mul_nonneg t g)) L
  unfold ceiling signalBound
  positivity

/-- One planar launch works simultaneously for every spatial kernel and
every angular approximation. The time and field bounds are allowed to
depend on L, the chosen momentum stop. -/
theorem reference (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i)
    (a : Source q T ρ M N P G) (hr : ∀ i, Measurable (rate i))
    (p : 0 < T) (lp : P < L) (f₁ : Fits l M P) (f₂ : Fits r M P)
    (me : Measurable H) (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ z, H z 2 = 0)
    (hb : 0 ≤ b) (pz : 0 ≤ Z) (large : b+T+3+2*(b+1) ≤ R)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W) :
    let C := ceiling q M N D L T
    0 < life q T P L C ∧ ∃ (x₀ : Total) (v : MemLp (traceField axis W H) 2 volume),
      Start q M P R x₀ ∧ ⇑x₀ =ᵐ[ν] init l r axis R Z ∧
      Slab axis T b W x₀ (RelBackground.coilState v) noField ∧
      ∀ {δ h : ℝ} {k : MaxwellGroup.Kernel}, 0 < δ → k.UnitAt h → h ≤ 1 →
      ∃ u f S, Model m q pm k p.le noField axis W (ρ+δ⁻¹) M N P R (a.gain hr δ)
        x₀ (RelBackground.coilState v) u f ∧
        Stop q (E k p.le u) (R+T) P T L S ∧ life q T P L C ≤ S ∧
        ∀ t ∈ Icc 0 S, (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0) ∧
          (∀ᵐ z ∂ν, Z+1+t < |⟪z.1,axis⟫| → f t z = 0) ∧
          ∀ x ∈ closedBall (0:Space) (R+T),
            ‖(E k p.le u).val t x‖ ≤ C ∧ ‖(B k p.le noField u).val t x‖ ≤ C := by
  obtain ⟨x₀,j,e⟩ := launch f₁ f₂ a.safe.start.le axis R Z
  have v := trace_mem axis W me bd
  have c := ceiling_nonneg q L a.safe.start.le a.safe.growth
    ((norm_nonneg _).trans (bd 0)) p.le
  have pr : 0 ≤ R := by linarith
  refine ⟨life_pos p lp c,x₀,v,j,e,slab v e axis_norm hb (by linarith) large,?_⟩
  intro δ h k pd unit small
  obtain ⟨u,f,w⟩ := model m q pm k p.le noField axis W (a.bounded hr pd)
    (a.local_gain hr δ) (a.momentum hr δ) j.spatial j.momentum j.box (RelBackground.coil_real v)
  obtain ⟨S,o⟩ := stop q (E k p.le u) (R+T) p lp
  have a' := fun t ht x hx => w.bound (t := t) (x := x) unit small tangent wide bd j pr pd o ht hx
  exact ⟨u,f,S,w,o,o.lower c (fun t ht x hx => (a' t ht x hx).1),
    fun t ht => ⟨w.support j pr pd o ht,
      (w.normal pd (init_out e) pz axis_norm (Icc_subset_Icc_right o.le ht)).1,a' t ht⟩⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
