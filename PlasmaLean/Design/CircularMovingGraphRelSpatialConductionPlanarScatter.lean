/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTail

/-! # Angular scattering makes no leading odd contribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable (r : Realization T e M P D Z L d par angle H l r₀)
    {f : Space → ℝ} {α ε : ℝ}

variable {w : Space → ℝ}

private theorem integrated (a : Launch l L) (b : Launch r₀ L) (i : Fin 6)
    {A : ℝ} (k : PhaseBox A (ballistic l r₀)) (m : Measurable w)
    (j : IntegrableOn w (closedBall 0 L)) (odd : ∀ p, w (halfTurn p) = -w p)
    (pU : 0 ≤ U) (ph : 0 < h) :
    (∫ z in front h, |moment (linePhase r.b r.g) L i w z|) / h^2 ≤
      U * (phaseError (linePhase r.b r.g) (ballistic l r₀) i h L / h^2) +
        2 * (r.C+A) * tail w L U := by
  have v := r.solution.bounds.phase
  obtain ⟨d,eq⟩ := distance_int v k L h i
  let y := (r.C+A)*tail w L U
  have py : 0 ≤ y := by
    have pc := ((v 0).2 0 0).1.trans ((v 0).2 0 0).2
    have pb := ((k 0).2 0 0).1.trans ((k 0).2 0 0).2
    exact mul_nonneg (add_nonneg pc pb)
      (integral_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _)))
  have b₁ := d.integrable.const_mul U
  have b₂ := (integrableOn_const (C:=y) (front_finite h).ne).integrable
  rw [div_le_iff₀ (sq_pos_of_pos ph)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (b₁.add b₂)
    (ae_of_all _ (fun z => moment_price a b v k i z m j odd pU))).trans
  rw [integral_add' b₁ b₂,integral_const_mul,eq,setIntegral_const,smul_eq_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right (front_area ph.le) py)).trans
  unfold y
  exact le_of_eq (by field_simp)

theorem odd_moment_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α) (pz : 0 < Z)
    (m : Measurable w) (j : IntegrableOn w (closedBall 0 L))
    (odd : ∀ p, w (halfTurn p) = -w p) :
    Tendsto (fun h : ℝ => (∫ z in front h, |moment (linePhase r.b r.g) L i w z|) / h^2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,k⟩ := ballistic_box l r₀
  have lim := strong_limit r a b law pa r.pt pz
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pe
  have e : 0 < ε/2 := by positivity
  have t := (tail_limit m j).const_mul (2*(r.C+A))
  rw [mul_zero] at t
  obtain ⟨U,pu,hu⟩ := ((eventually_ge_atTop 0).and (t.eventually (gt_mem_nhds e))).exists
  have y := lim.const_mul U
  rw [mul_zero] at y
  filter_upwards [self_mem_nhdsWithin,y.eventually (gt_mem_nhds e)] with h ph hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (integral_nonneg (fun _ => abs_nonneg _)) (sq_nonneg _))]
  apply (integrated r a b i k m j odd pu ph).trans_lt
  exact (add_lt_add hh hu).trans_eq (add_halves _)

def scatter (angle : Fin 6 → ℝ → ℝ) (i : Fin 6) (f : Space → ℝ) (p : Space) :=
  angle i ‖p‖ * Bath.AngleTest.lap f p

theorem scatter_int (c : ContDiff ℝ ∞ f) (i : Fin 6) (s : Pulse.Sample.Singular L angle) :
    IntegrableOn (scatter angle i f) (closedBall 0 L) :=
  (Bath.AngleTest.integrable (c.of_le (by simp)) (s i).choose_spec).1.mono_set
    (closedBall_subset_ball (lt_add_one L))

/-- Includes an inverse-cube angular rate with no cutoff at zero. -/
theorem scatter_limit (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ s, 0 < s → angle i s = α/s^3) (pa : 0 ≤ α) (pz : 0 < Z)
    (c : ContDiff ℝ ∞ f) (odd : ∀ p, f (halfTurn p) = -f p) :
    Tendsto (fun h : ℝ => (∫ z in front h,
      |moment (linePhase r.b r.g) L i (scatter angle i f) z|) / h^2)
      (𝓝[>] 0) (𝓝 0) := by
  apply odd_moment_limit r a b law pa pz _ (scatter_int c i r.sing)
  · intro p
    simp only [scatter,LinearIsometryEquiv.norm_map,odd_lap c odd,mul_neg]
  exact ((r.measurable i).comp continuous_norm.measurable).mul
    (Bath.AngleTest.lap_cont (c.of_le (by simp))).measurable

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
