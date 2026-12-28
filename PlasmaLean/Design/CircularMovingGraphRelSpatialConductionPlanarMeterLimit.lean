/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarGrowing

/-! # The planar identification for the actual metered pulses -/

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

theorem signal_integrable (u : Realization T e M P D Z L d par angle H l r₀)
    (a : PhysicalFace Ψ j) (q : AnglePoint) :
    IntegrableOn (signal e L (linePhase u.b u.g)) (Ioc 0 T) := by
  have i := disk_integrable a q (line_integrable u (outward Ψ j q))
  refine i.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact disk_reduces (a.rotation q) u (Ioc_subset_Icc_self ht)

private theorem past_approx {f g : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (j : ∀ᶠ n in atTop, IntegrableOn (f n) (Ioc 0 T))
    (k : ∀ n, IntegrableOn (g n) (Ioc 0 T)) (l : IntegrableOn w (Ioc 0 T))
    (h : Tendsto (fun n => ∫ t in Ioc 0 T, |f n t - g n t|) atTop (𝓝 0))
    (m : Tendsto (fun n => ∫ t in Ioc 0 T, |f n t - w t|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |g n t - w t|) atTop (𝓝 0) := by
  have s := h.add m
  rw [add_zero] at s
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_ s
  filter_upwards [j] with n hn
  have u := (hn.sub (k n)).abs
  have v := (hn.sub l).abs
  simp only [Pi.sub_apply] at u v
  rw [← integral_add u v]
  refine integral_mono ((k n).sub l).abs (u.add v) ?_
  intro t
  dsimp only
  rw [abs_sub_comm (f n t) (g n t)]
  exact abs_sub_le _ _ _


/-- For the certified metered runs, the actual inner longitudinal
probe converges in L¹ time to the prescribed planar current. -/
theorem Growing.inner_probe (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.i w.v.F q) (components w.Ψ w.i w.v.G q))
      (plasmaSeed x (chargeUnit ε)) (plasmaSeed y (chargeUnit ε))) :
    Tendsto (fun n => ∫ t in Ioc 0 T,
      |meterProbe (r n) T w.Ψ w.i q t -
        signal (chargeUnit ε) L (linePhase u.b u.g) t|) atTop (𝓝 0) := by
  obtain ⟨k,δ,seq,b,lim⟩ := ex.diagonal (device_inner w) q short.2.le
  have point := b.inner_probe short short.2.le length u
  exact past_approx ((b.presented short).mono fun i p =>
    probe_integrable p (device_inner w) (scale i) q)
    (fun i => meterProbe_integrable (r i) (device_inner w) T q)
    (signal_integrable u (device_inner w) q) lim point

/-- For the certified metered runs, the actual outer longitudinal
probe converges in L¹ time to the prescribed planar current. -/
theorem Growing.outer_probe (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (length : 2*T+2 ≤ Z)
    (u : Realization T (chargeUnit ε) M P D Z L w.a.p par angle
      (step (components w.Ψ w.o w.v.G q) (components w.Ψ w.o (w.H+w.v.correction.Y) q))
      (plasmaSeed y (chargeUnit ε)) (vacuumSeed (charges (chargeUnit ε)))) :
    Tendsto (fun n => ∫ t in Ioc 0 T,
      |meterProbe (r n) T w.Ψ w.o q t -
        signal (chargeUnit ε) L (linePhase u.b u.g) t|) atTop (𝓝 0) := by
  obtain ⟨k,δ,seq,b,lim⟩ := ex.diagonal (device_outer w) q short.2.le
  have point := b.outer_probe short short.2.le length u
  exact past_approx ((b.presented short).mono fun i p =>
    probe_integrable p (device_outer w) (scale i) q)
    (fun i => meterProbe_integrable (r i) (device_outer w) T q)
    (signal_integrable u (device_outer w) q) lim point

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
