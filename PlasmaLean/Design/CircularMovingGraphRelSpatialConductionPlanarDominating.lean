/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCapped

/-! # A uniform dominating function independent of the choice of column -/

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

private theorem averaged_bound {f g : ℝ → ℝ} {A : ℝ} (ph : h ∈ Ioc (0:ℝ) 10)
    (same : f =ᵐ[volume.restrict (Ioc 0 10)] g)
    (bound : ∀ t ∈ Icc 0 10, |g t| ≤ A*t^2) : |averaged f h| ≤ A/3 := by
  have j : IntegrableOn (fun t => A*t^2) (Ioc 0 h) :=
    (Continuous.integrableOn_Icc (by fun_prop : Continuous fun t : ℝ => A*t^2)).mono_set
      Ioc_subset_Icc_self
  rw [averaged,abs_div,abs_of_pos (pow_pos ph.1 3),div_le_iff₀ (pow_pos ph.1 3),
    ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le j.integrable ?_).trans
  · rw [integral_const_mul,← intervalIntegral.integral_of_le ph.1.le,integral_pow]
    norm_num
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ph.2)) same] with t ht eq
  rw [eq,Real.norm_eq_abs]
  exact bound t ⟨ht.1.le,ht.2.trans ph.2⟩

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

theorem dominating (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (φ e D : ℝ) (pc : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ F : ℝ → ℝ → ℝ, CappedCut w x y e M P D Z L C par α φ F →
      ∀ h ∈ Ioc (0:ℝ) 10, ∀ s ∈ Icc 0 (2*π), |averaged (F s) h| ≤ A := by
  have sing : Pulse.Sample.Singular L (fun i s => α i/s^3) :=
    fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (pos i)⟩
  obtain ⟨K,pK,u⟩ := drive_bound w.a.p par e M P D 10 pc sing
  obtain ⟨R,pR,f⟩ := bounded_speed w.wall.reg w.i w.v.dom.inner w.wall.first φ
  obtain ⟨S,pS,g⟩ := bounded_speed w.wall.reg w.o w.v.dom.outer w.wall.last φ
  refine ⟨(R*K+S*K)/3,by positivity,?_⟩
  intro F v h ph s hs
  obtain ⟨r,p,q,j⟩ := v s hs
  rw [j]
  apply averaged_bound ph (trace_selected w x y r m hc hq hz cap pos).2.1
  intro t ht
  rw [continuousTrace,Pair.trace,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _),
    mul_assoc R,mul_assoc S]
  exact add_le_add (mul_le_mul (f s hs) (u r.first p t ht) (abs_nonneg _) pR)
    (mul_le_mul (g s hs) (u r.last q t ht) (abs_nonneg _) pS)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
