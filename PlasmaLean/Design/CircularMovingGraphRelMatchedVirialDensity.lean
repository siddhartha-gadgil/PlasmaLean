/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialStrict
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthCooling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthDensity
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueReserve

/-! # Electron density and the actual pressure floor at a loaded launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

/-- Pointwise electron number in reference coordinates, with the dipole
and traceless correction integrated over momentum spheres. -/
def number (J : Gaps u) (x : Zone v.a c 1) (r : ℝ) (S : Ray.MatrixField) (y : Space) : ℝ :=
  (calibrated x).number (cold (fraction r (outsideRegion v) y)) (J.pressure r y) (S y)


private theorem rescaled_int {F : Flight.Species.Phase → ℝ}
    (l : 0 < Λ) (k : HasCompactSupport F)
    (s : Continuous (fun z : Space × Space => F (z.1,2,z.2))) :
    Integrable (fun y : Space => ∫ p : Space, F (Λ • y,2,p)) := by
  let G : Space × Space → ℝ := fun z => F (Λ • z.1,2,z.2)
  let a : Flight.Species.Phase → Space × Space := fun y => (Λ⁻¹ • y.1,y.2.2)
  have h : Continuous G := s.comp
    (show Continuous (fun z : Space × Space => (Λ • z.1,z.2)) by fun_prop)
  have i : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      (k.isCompact.image (show Continuous a by unfold a; fun_prop)) ?_
    intro z hz
    refine ⟨(Λ • z.1,2,z.2),subset_tsupport F hz,?_⟩
    simp only [a,inv_smul_smul₀ l.ne']
  have g : Integrable G (volume.prod volume) := h.integrable_of_hasCompactSupport i
  exact g.integral_prod_left

include d

/-- The number density is an integrable function for every loaded
launch, without an additional size condition. -/
theorem number_int : Integrable (number J x (w/Λ) (D (w/Λ))) := by
  have g := rescaled_int d.length d.initial.compact (d.initial.smooth 2).continuous
  refine g.congr (ae_of_all _ fun y => ?_)
  obtain ⟨j,k⟩ := scalar_data J (T:=D (w/Λ)) d.length w (Λ • y)
  rw [inv_smul_smul₀ d.length.ne'] at j k
  have t := cold_range (Mollifier.range (div_pos d.width d.length) (outsideRegion v) y)
  dsimp only
  rw [launch_integral x (q:=chargeUnit ε)
    (J.state w Λ (D (w/Λ))) (Λ • y) (t.1.trans_eq j.symm),j,k]
  unfold number
  have l : (J.state w Λ (D (w/Λ))).stress (Λ • y) = D (w/Λ) (Λ⁻¹ • Λ • y) := rfl
  rw [l,inv_smul_smul₀ d.length.ne']

/-- The lower bound on the measured scalar pressure uses the data
of Initial directly. No bound on the density at the cold edge is required. -/
theorem trace_floor (y : Space) :
    14.4 * fraction (w/Λ) (outsideRegion v) y ≤ pressure J (w/Λ) (D (w/Λ)) y := by
  have h := d.initial.lower (Λ • y)
  have l := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet (Λ • y)
  rw [mul_div_cancel₀ _ d.length.ne',inv_smul_smul₀ d.length.ne'] at l
  rw [l,trace_identity (physical_moments d.profile.data d.width d.length d.stress
    (Λ • y)).2.2.2,inv_smul_smul₀ d.length.ne'] at h
  unfold pressure
  linarith only [h]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
