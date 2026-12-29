/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedParameters

/-! # Pointwise limits for occupied gas and vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mollifier Column
variable {τ β c e K₀ Rₘ C K D : ℝ} {v : Device τ β} {u : Traces v} {J : Gaps u}
    {z : Zone v.a c 1} {w Λ : ℕ → ℝ} {b : ℕ → Space}
    {S : ℕ → Space → Space →ₗ[ℝ] Space} {m : Means}

theorem gas_limit (pw : ∀ n, 0 < w n) (pl : ∀ n, 0 < Λ n)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (corr : ∀ n, Correction J (w n/Λ n) K₀ (S n))
    (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m))
    (pos : 0 < m.1) (z : Zone v.a c 1) (pe : 0 < e) (y : Species.Momentum) :
    Tendsto (fun n => launch z e (J.state (w n) (Λ n) (S n)) (b n,y)) atTop
      (𝓝 (((calibrated z).profile e (cold m.1) (blend m) 0 0).val y)) := by
  have pr := blend_limit h
  have a := (thin.const_mul K₀).mul pr
  rw [mul_zero,zero_mul] at a
  have j : Tendsto (fun n => (J.state (w n) (Λ n) (S n)).current (b n)) atTop (𝓝 0) := by
    have c := current_limit u pw pl large thin b
    exact c.congr (fun n =>
      (J.physical_source (S n) (pw n) (pl n) (b n)).symm)
  apply profile_limit (S:=fun n => S n ((Λ n)⁻¹ • b n))
    (calibrated z) (cold_range (means_range pw h).1).1 pe
    (cold_cont pos h.fst_nhds) pr _ a j
  intro n X
  rw [pressure_scale J (pl n)]
  exact (corr n).bound _ X

theorem edge_limit (pw : ∀ n, 0 < w n) (pc : 0 < C)
    (a : ∀ n, Profile J z e (w n) (Λ n) Rₘ C K D (S n))
    (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m))
    (zero : m.1 = 0) (y : Species.Momentum) :
    Tendsto (fun n => launch z e (J.state (w n) (Λ n) (S n)) (b n,y)) atTop (𝓝 0) := by
  obtain ⟨B,pB,g⟩ := pressure_bounds J
  let s (n : ℕ) := (means J (w n) (Λ n) (b n)).1
  have i (n : ℕ) : s n ∈ Icc (0:ℝ) 1 := Mollifier.range (pw n) _ _
  have j : Tendsto s atTop (𝓝 0) := zero ▸ h.fst_nhds
  have lim := ((cold_limit i j).const_mul B).const_mul C
  rw [mul_zero,mul_zero] at lim
  apply squeeze_zero (fun n => ((a n).data.cap _).1) _ lim
  intro n
  have p := (a n).data.prepared (b n)
  have k := p.cap y
  rw [p.profile,scale_eq,pressure_eq] at k
  refine k.trans (mul_le_mul_of_nonneg_left ?_ pc.le)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (g (pw n) (Λ n) (b n)).2
    (pow_nonneg (cold_range (i n)).1.le _)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
