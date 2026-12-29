/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedField

/-! # Maxwell constraints and the quiet part of the smooth launch -/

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

variable {τ β : ℝ} {v : Device τ β} {w L r R M : ℝ}
    {S : Space → Space →ₗ[ℝ] Space}
    {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

open Mollifier

theorem field_real (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    RealState (field v p l) := by
  filter_upwards [field_ae v p l] with x h i
  rw [h]
  fin_cases i <;> simp [MaxwellGroup.magnetic]

theorem field_weak (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    Stress.WeakSolenoidal univ (Traces.physical v w L) := by
  intro ψ c k _
  have d : ContDiffOn ℝ 1 (Traces.physical v w L) univ :=
    ((physical_smooth v p l).of_le (by simp)).contDiffOn
  obtain ⟨G,reg,cp,h⟩ := Stress.localize isOpen_univ isClosed_univ d
    (fun x _ => physical_div v p l x) c k (subset_univ _)
  rw [show (fun x => fderiv ℝ ψ x (Traces.physical v w L x)) = fieldDiv G from
    funext (fun x => (h x (mem_univ x)).2.symm)]
  exact ⟨integrable_fieldDiv reg cp.isCompact (fun _ j => image_eq_zero_of_notMem_tsupport j),
    integral_fieldDiv_eq_zero reg cp⟩

theorem field_gauss (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) →
      MaxwellGroup.divergence (field v p l) φ ψ = 0 :=
  magnetic_divergence (field_weak v p l) (field_ae v p l)

theorem field_quiet (u : Traces v) (p : 0 < w) (l : 0 < L) {x : Space}
    (h : ball x R ⊆ (thickening w (expand L (faces v)))ᶜ) :
    WaveZone.Stationary (field v p l) x R :=
  MaxwellGroup.patch isOpen_univ (subset_univ _)
    ((physical_smooth v p l).of_le (by simp)).contDiffOn
    (fun _ j => physical_off p l u (h j)) ((field_ae v p l).mono fun _ a _ => a)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
