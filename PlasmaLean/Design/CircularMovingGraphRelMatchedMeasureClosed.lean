/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureCells

/-! # All-time comparison of complete resolved pulses with the radial gases -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}


theorem Benchmark.closed (pr : 0 ≤ r) (size : r+10 < J₀)
    (off : Clear v w Λ (J₀+1) b) {A₀ : ℝ}
    (initial : phaseDistance 0 b J₀ a.data.total Y 0 ≤ A₀)
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U) :
    Error U V Y (ball b r) L (g.factor * A₀) ∧
    ∀ t ∈ Icc (0:ℝ) 10, ‖localization b r (history a m t - field v pw pl)‖^2 ≤ g.factor * A₀ := by
  refine ⟨transfer a m g.ref measurableSet_ball measure_ball_lt_top.ne h₀ sg tr ?_,
    g.field_bound a m pr size off initial⟩
  obtain ⟨M,_,c⟩ := error_cap (J:=J) (x:=x) g.ref N
  filter_upwards [g.phase a m pr size off initial] with t f i
  exact ⟨(Stability.bounded_integral measure_ball_lt_top.ne (c a m i t).1
    (error_nonneg a m i t) (c a m i t).2).1,f i⟩

/-- The two extra spatial units leave room for the regularized field
and for the strictness of the cone around the ten-second time interval. -/
theorem Benchmark.closed_unit (d : 0 < D) (off : Clear v w Λ 13 b)
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • b)))
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U) :
    let E := g.factor * (cost x Rₘ 12 * (D * (w/Λ))^2)
    Error U V Y (ball b 1) L E ∧
    ∀ t ∈ Icc (0:ℝ) 10, ‖localization b 1 (history a m t - field v pw pl)‖^2 ≤ E := by
  have q : Clear v w Λ (12+1) b := by norm_num; exact off
  exact g.closed a m zero_le_one (by norm_num) q
    (a.initial_bound (r:=12) (b:=0) (z:=b) pw pl d (by norm_num)
      (by simpa using q.mono (le_add_of_nonneg_right zero_le_one)) (by simpa using e₀)) h₀ sg tr

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
