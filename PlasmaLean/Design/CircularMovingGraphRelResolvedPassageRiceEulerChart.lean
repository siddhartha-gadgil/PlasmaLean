/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitAnalytic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitSurface
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxScaledGauss
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceApprox

/-! # An inward unit normal and its Gauss identity on a scaled analytic torus -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

/-- The unit normal points into the core. Its value depends only on the
physical point, even on the seams of the angular square. -/
structure Chart (A : Set Space) (X : Gross.Angle → Space) where
  reg : Cuts.Regular A
  smooth : ContDiff ℝ 2 X
  N : Gross.Angle → Space
  cn : Continuous N
  unit : ∀ q, ‖N q‖ = 1
  fibre : ∀ q p, X q = X p → N q = N p
  gauss : ∀ g : Space → ℝ, ContDiff ℝ 1 g → ∀ v,
    (∫ z in A, fderiv ℝ g z v) =
      -(∫ q in Gross.angles, ‖Gross.normal X q‖ * (⟪v,N q⟫ * g (X q)))

theorem chart_torus {ι : ℝ} (e : EmbeddedTorus R Z)
    (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ) (w : Irrational ι)
    (ne : (PhaseData.core R Z).Nonempty) (cp : IsCompact (closure (PhaseData.core R Z))) :
    Nonempty (Chart (PhaseData.core R Z) (Forms.torusMap R Z)) := by
  obtain ⟨i,m⟩ := as_face e a w
  obtain ⟨j,b,h⟩ := i.oriented e (congrArg Set.range m) ne cp
  have f : j.toTestFace.map = Forms.torusMap R Z :=
    (congrArg (fun x : ClockFace => x.toTestFace.map) b).trans m
  have z : PhaseData.core j.R j.z = PhaseData.core R Z := by
    unfold PhaseData.core
    rw [show Forms.torusMap j.R j.z = Forms.torusMap R Z from f]
  have ax : Axis.circle 0 ∈ PhaseData.core R Z := by
    obtain ⟨q,d⟩ := ne
    exact mem_pathComponentIn_self (pathComponentIn_subset (JoinedIn.symm d))
  refine ⟨⟨regular_core e cp,e.toPeriodicC2Torus.contDiff_torusMap,j.N,j.cn,j.unit,
    fun q p k => normal_descends j q p (by rw [f,k]),?_⟩⟩
  intro g c v
  have k := translate_boundary j (z.symm ▸ h) (z.symm ▸ ax) (z.symm ▸ cp) c v
  rw [z,cellMeasure,Measure.prod_restrict] at k
  rw [k,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [Gross.normal_size,CurvedFace.area,f,inner_neg_right]
  ring

/-- Physical length dilation costs the square of the scale on the face. -/
def Chart.scale (b : Chart A X) (p : 0 < ℓ) :
    Chart (Gross.region A ℓ) (ℓ • X) where
  reg := by
    have q := Gross.regular 0 p b.reg
    have a : Gross.resize 0 ℓ = (fun x : Space => ℓ • x) := by funext x; simp [Gross.resize]
    rwa [a] at q
  smooth := contDiff_const.smul b.smooth
  N := b.N
  cn := b.cn
  unit := b.unit
  fibre := fun q r h => b.fibre _ _ ((Homeomorph.smulOfNeZero ℓ p.ne' :
    Space ≃ₜ Space).injective h)
  gauss := by
    intro g c v
    let f : Space → ℝ := fun x => g (ℓ • x)
    have d : ContDiff ℝ 1 f := c.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => ℓ • x))
    have h (x : Space) : fderiv ℝ f x (ℓ⁻¹ • v) = fderiv ℝ g (ℓ • x) v := by
      have u : fderiv ℝ f x = _ :=
        ((c.differentiable one_ne_zero (ℓ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ℓ)).fderiv
      rw [u]
      simp [inv_mul_cancel_left₀ p.ne']
    have j := Dilute.spatial p b.reg.op.measurableSet
      (fun y => fderiv ℝ f y (ℓ⁻¹ • v))
    simp only [h,Dilute.back,smul_inv_smul₀ p.ne',smul_eq_mul] at j
    have r : Gross.region A ℓ = Dilute.region ℓ A := Dilation.scaled_region p A
    rw [r,j,show (∫ x in A, fderiv ℝ g (ℓ • x) v) =
      ∫ x in A, fderiv ℝ f x (ℓ⁻¹ • v) by simp only [h],
      b.gauss f d,mul_neg,← integral_const_mul]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with q
    rw [real_inner_smul_left,Gross.normal_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    dsimp only [f,Pi.smul_apply]
    field_simp

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
