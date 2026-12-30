/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRun

/-! # The smooth launch and the first-stop equations on the same data -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}
variable {S : Space → Space →ₗ[ℝ] Space}
   {u : Mollifier.Traces v} {J : Mollifier.Gaps u} {Rₘ C K D : ℝ}

open Mollifier

structure Profile (J : Gaps u) (x : Zone v.a c 1) (e w Λ Rₘ C K D : ℝ)
    (S : Space → Space →ₗ[ℝ] Space) where
  result : LaunchResult J x e w Λ Rₘ C K D S
  data : SpatialLaunch x e Rₘ C K (gas v w Λ) (J.state w Λ S)
  maxwell : ∀ᵐ z, Flight.Species.density (charges e) data.total z = 0 ∧
    Flight.Species.current masses (charges e) masses_pos data.total z =
      electric (fieldCurl (Traces.physical v w Λ) z)

theorem profile (i : LaunchResult J x e w Λ Rₘ C K D S) :
    Nonempty (Profile J x e w Λ Rₘ C K D S) := by
  obtain ⟨d,h⟩ := i.seeds
  exact ⟨⟨i,d,h⟩⟩

theorem Profile.initial (a : Profile J x e w Λ Rₘ C K D S)
    (pw : 0 < w) (pl : 0 < Λ) (le : C*K ≤ M) (lm : Rₘ ≤ P₀)
    (inc : gas v w Λ ⊆ closedBall 0 (Λ*R)) :
    Mild.Prepared e M P₀ (Λ*R) a.data.total (field v pw pl) :=
  ⟨enlarge_start (launch_start a.data le inc) lm,field_real v pw pl,field_gauss v pw pl⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
