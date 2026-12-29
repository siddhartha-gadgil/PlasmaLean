/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressMoment

/-! # Physical Maxwell and particle rows under the common dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

/-- Total, including the imposed field. -/
def magnetic (v : Device τ β) (w L : ℝ) (x : Space) :=
  Traces.physical v w L x + v.H (L⁻¹ • x)

/-- Total symmetric stress in kinetic pressure units. -/
def totalRow (F : Flight.Species.Phase → ℝ) (B : Space → Space) (e x : Space) :=
  particleRow (fun y => F (x,y)) e + row 0 (B x) e

def corrected (J : Gaps u) (r : ℝ) (S : Space → Space →ₗ[ℝ] Space) (e x : Space) :=
  stress J r x e + S x e

theorem pressure_identification (J : Gaps u) (S : Space → Space →ₗ[ℝ] Space) (l : 0 < L)
    (x : Space) :
    (J.state w L S).pressure x = J.pressure (w/L) (L⁻¹ • x) := by
  have j := trial_expand l (w/L) 32 28.8 J.F J.G v.v.dom.oi.measurableSet
    v.v.dom.oo.measurableSet x
  rw [mul_div_cancel₀ _ l.ne'] at j
  exact j

theorem physical_moments (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (p : 0 < w) (l : 0 < L) (s : Correction J (w/L) M S) (x : Space) :
    let F : PhasePoint → ℝ := fun y => launch z q (J.state w L S) (x,y)
    particleCharge q F = 0 ∧ particleMomentum F = 0 ∧
      particleCurrent q F = fieldCurl (Traces.physical v w L) x ∧
      ∀ e, particleRow F e = J.pressure (w/L) (L⁻¹ • x) • e+S (L⁻¹ • x) e := by
  obtain ⟨a,b,c,h⟩ := pointwise d x (s.symmetric _)
  rw [pressure_identification J S l] at h
  exact ⟨a,b,c.trans (J.physical_source S p l x),h⟩

theorem physical_row (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (p : 0 < w) (l : 0 < L) (s : Correction J (w/L) M S) (e : Space) :
    totalRow (launch z q (J.state w L S)) (magnetic v w L) e =
      fun x => corrected J (w/L) S e (L⁻¹ • x) := by
  funext x
  rw [totalRow,(physical_moments d p l s x).2.2.2,corrected,Residual.stress]
  have h : magnetic v w L x = Residual.field v (w/L) (L⁻¹ • x) := rfl
  rw [h,row,row]
  module

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
