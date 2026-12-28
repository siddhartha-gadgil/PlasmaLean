/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakApprox

/-! # The volume current has the signed opening law -/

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


variable {f k : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}

private theorem uniform_error (a : ∀ n, IntegrableOn (f n) (Ioc 0 T))
    (b : ∀ n, IntegrableOn (k n) (Ioc 0 T))
    (small : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |k n t - f n t| < δ) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |k n t - f n t|) atTop (𝓝 0) := by
  have z : (∫ _ in Ioc 0 T, (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← z]
  refine tendsto_integral_filter_of_norm_le_const (F := fun n t => |k n t - f n t|)
    (f := fun _ => (0:ℝ)) (μ := volume.restrict (Ioc 0 T))
    (.of_forall fun n => ((b n).sub (a n)).abs.aestronglyMeasurable) ⟨1,?_⟩ ?_
  · filter_upwards [small 1 one_pos] with n h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_abs]
    exact (h _ (Ioc_subset_Icc_self ht)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply Metric.tendsto_nhds.mpr
  intro δ h
  filter_upwards [small δ h] with n e
  rw [Real.dist_eq,sub_zero,abs_abs]
  exact e t (Ioc_subset_Icc_self ht)

theorem Reading.uniform (a : Reading T C B f g)
    (b : ∀ n, IntegrableOn (k n) (Ioc 0 T))
    (small : ∀ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, |k n t - f n t| < δ) :
    Reading T C B k g := by
  refine ⟨b,a.continuous,a.bound,?_,a.coefficient⟩
  have lim := (uniform_error a.integrable b small).add a.limit
  rw [zero_add] at lim
  have i : IntegrableOn g (Ioc 0 T) :=
    (a.continuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_ lim
  intro n
  have j := ((b n).sub (a.integrable n)).abs
  have h := ((a.integrable n).sub i).abs
  simp only [Pi.sub_apply] at j h
  rw [← integral_add j h]
  exact integral_mono ((b n).sub i).abs (j.add h) (fun _ => abs_sub_le _ _ _)

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


/-- A detector with the tangential longitude trace on both interfaces
has a definite signed response. The detector is applied directly to
the nonlinear current on all of space, without spatial smoothing. -/
theorem Growing.volume_reading (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (he : chargeUnit ε ≠ 0)
    {A : Space → Space} (c : Continuous A) (k : HasCompactSupport A)
    (i : Tracks w.Ψ w.i A) (o : Tracks w.Ψ w.o A) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (2*π * launchImpulse w x y (chargeUnit ε) 1 0)
        (fun n t => volumeTest (scale n) (density (r n) t) A) g := by
  obtain ⟨C,g,u⟩ := ex.torus_columns short (by norm_num : (11:ℝ) ≤ 14) bd large he
  refine ⟨C,g,u.uniform (fun n => volume_test_integrable (r n) (ex.positive n) c k T) ?_⟩
  intro δ hd
  filter_upwards [ex.volume_approx c k i o hd] with n a t h
  exact a t ⟨h.1,h.2.trans short.2.le⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
