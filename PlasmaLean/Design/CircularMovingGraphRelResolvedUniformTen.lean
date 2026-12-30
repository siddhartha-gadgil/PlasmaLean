/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformContinuation

/-! # A common ten-second launch for any bounded range of scattering strengths -/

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

/-- Choose the angular ceiling first. Geometry, both spatial scales,
the initial profile and all momentum gates may then be held fixed
while the six angular coefficients are selected independently. -/
theorem Family.ten_seconds_box (a : Family J x e K₀ 10)
    (pe : 0 < e) (U : ℝ) :
    ∃ L₀ > a.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, ∃ pw : 0 < w, ∃ pl : 0 < Λ, ∀ S, Correction J (w/Λ) K₀ S →
      Nonempty (Profile J x e w Λ a.Rₘ a.C a.K a.D S) ∧
      ∀ b : Profile J x e w Λ a.Rₘ a.C a.K a.D S, ∀ α : Fin 6 → ℝ, (∀ i, α i ∈ Icc (0:ℝ) U) →
      Nonempty (Solution v pw pl e 10 (by norm_num) a.P a.P₀ a.R a.N a.Q L
        (Sensors.radial _ a.box F hi) (fun i t => α i/t^3) b.data.total 10) := by
  obtain ⟨_,bd⟩ := v.cap
  obtain ⟨_,_,_,_,_,_,_,hq,hc⟩ := a.compatible
  have pq : 1 ≤ a.Q :=
    (show (1:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans hc)
  have budget := common_box bd (by norm_num : (0:ℝ) < 10) pq hq U a.box e a.R
  obtain ⟨L₀,h,g⟩ := a.uniform_continuation (by norm_num)
    (rates:=fun α => ∀ i, α i ∈ Icc (0:ℝ) U) (fun _ ha i => (ha i).1) bd pq budget
  exact ⟨L₀,h,fun L hl F hf hi => g L hl F hf hi (a.limits pe (h.le.trans hl) hi)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
