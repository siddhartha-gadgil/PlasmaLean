/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureCone

/-! # Approximation bounds uniform on every strict prefix of a complete resolved pulse -/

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
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)

theorem Benchmark.approximations (ap : 0 ≤ A) (endtime : A < T) (pr : 0 ≤ r)
    (size : r+T < J₀) (off : Clear v w Λ (J₀+1) (b+z))
    {U : ℝ} (initial : phaseDistance b z J₀ a.data.total Y 0 ≤ U) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 (g.factor*U)) ∧ ∀ᶠ n in atTop,
      Near b z r A ap Y (m.k n) (field v pw pl) (prefixHistory endtime.le (m.run n).u)
        (m.run n).f (Z n) := by
  have f := g.rim_vanish m.thin N A J₀
  refine ⟨fun n => g.rimCost N A J₀ (m.ε n) + g.factor * U,
    by simpa only [zero_add] using f.add_const (g.factor * U),?_⟩
  filter_upwards [m.reach _ endtime,m.thin.eventually (gt_mem_nhds zero_lt_one),
    m.thin.eventually (gt_mem_nhds (show 0 < J₀-(r+A) by linarith))]
    with n hn le t
  exact g.control_run a (m.run n) ap hn pr (by linarith) (m.unit n) (m.pos n) (m.pos n)
    (off.mono (add_le_add_right le.le _)) initial

/-- On any strictly interior comparison cone the initial discrepancy
costs at most a uniform constant times (w/Λ)² in the limiting bound,
including both electric and magnetic Maxwell components. -/
theorem Benchmark.on_ball (ap : 0 ≤ A) (endtime : A < T) (pr : 0 ≤ r) (d : 0 < D)
    (size : r+T < J₀) (off : Clear v w Λ (J₀+1) (b+z))
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • (b+z)))) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 (g.factor * (cost x Rₘ J₀ * (D * (w/Λ))^2))) ∧
    ∀ᶠ n in atTop, Near b z r A ap Y (m.k n) (field v pw pl)
      (prefixHistory endtime.le (m.run n).u) (m.run n).f (Z n) :=
  g.approximations a m ap endtime pr size off
    (a.initial_bound pw pl d (by linarith) (off.mono (le_add_of_nonneg_right zero_le_one)) e₀)

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
