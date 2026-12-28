/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeJac

/-! # The tangential longitude covector on a corrected face -/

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

open Forms PolynomialField Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

/-- This is the trace of dφ with its normal component removed. In
particular its pullback to the torus is still dφ. -/
def Tracks (Ψ : Space ≃ₜ Space) (j : CurvedFace) (A : Space → Space) : Prop :=
  ∀ q, A (movedPoint Ψ j q) =
    CurvedFace.longitudeField (movedPoint Ψ j q) -
      ⟪CurvedFace.longitudeField (movedPoint Ψ j q),outward Ψ j q⟫ • outward Ψ j q

def tubeField (Ψ : Space ≃ₜ Space) (j : CurvedFace) (A : Space → Space) (p : BoxPoint) :=
  tubeJac Ψ j p • A (normalTube Ψ j 1 p)

variable {A : Space → Space}

theorem Tracks.weighted (h : Tracks Ψ j A) (a : PhysicalFace Ψ j) (q : Plane) :
    tubeField Ψ j A (0,q) = ‖poloidal Ψ j q‖ • secondAxis Ψ j q := by
  obtain ⟨_,_,e,m⟩ := a.shape
  have pos := speed_pos a.reg j e m q
  have triple (n x : Space) : cross n (cross x n) = ⟪n,n⟫ • x - ⟪n,x⟫ • n := by
    ext k
    fin_cases k <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three,EuclideanSpace.real_norm_sq_eq] <;> ring
  rw [tubeField,a.jac_base,normalTube_base,h,secondAxis,firstAxis,
    ← crossBilinear_apply,map_smul,smul_smul,mul_inv_cancel₀ pos.ne',one_smul,
    poloidal,map_smul,crossBilinear_apply,triple,real_inner_self_eq_norm_sq,
    a.norm_out,one_pow,one_smul,real_inner_comm (outward Ψ j q)]

theorem Tracks.pullback (h : Tracks Ψ j A) (a : PhysicalFace Ψ j) (q v : Plane) :
    ⟪A (movedPoint Ψ j q), fderiv ℝ (movedPoint Ψ j) q v⟫ = v.2 := by
  rw [h,inner_sub_left,real_inner_smul_left,real_inner_comm (fderiv ℝ (movedPoint Ψ j) q v) (outward Ψ j q),
    a.perp_out,mul_zero,sub_zero]
  obtain ⟨_,_,e,m⟩ := a.shape
  rw [m]
  exact DFunLike.congr_fun (longitude e q) v

theorem PhysicalFace.tubeField_cont (a : PhysicalFace Ψ j) (c : Continuous A) :
    Continuous (tubeField Ψ j A) :=
  a.jac_cont.smul (c.comp (a.smooth_tube 1).continuous)

def offsetPoint (Λ : ℝ) (p : BoxPoint) : BoxPoint := (p.1/Λ,p.2)

theorem offsetPoint_cont (Λ : ℝ) : Continuous (offsetPoint Λ) :=
  (continuous_fst.div_const Λ).prodMk continuous_snd

theorem offsetPoint_lim (p : BoxPoint) :
    Tendsto (fun Λ : ℝ => offsetPoint Λ p) atTop (𝓝 (0,p.2)) :=
  (tendsto_const_nhds.div_atTop tendsto_id).prodMk_nhds tendsto_const_nhds

theorem normalBox_measure (R : ℝ) : volume.restrict (normalBox R) =
    (volume.restrict (Icc (-R) R)).prod (angles.prod angles) := by
  rw [angles,Measure.prod_restrict,Measure.prod_restrict,Measure.volume_eq_prod ℝ Plane,
    Measure.volume_eq_prod ℝ ℝ]
  rfl

theorem normalBox_meas (R : ℝ) : MeasurableSet (normalBox R) :=
  measurableSet_Icc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
local instance (R : ℝ) : IsFiniteMeasure (volume.restrict (normalBox R)) := by
  rw [normalBox_measure]
  infer_instance

def tubeError (Ψ : Space ≃ₜ Space) (j : CurvedFace) (A : Space → Space) (R Λ : ℝ) :=
  ∫ p in normalBox R, ‖tubeField Ψ j A (offsetPoint Λ p) - tubeField Ψ j A (0,p.2)‖

/-- Uniform in the release and in time. The normalized Jacobian and
the rescaled detector field are frozen at the interface. -/
theorem PhysicalFace.error_limit (a : PhysicalFace Ψ j) (c : Continuous A) (R : ℝ) :
    Tendsto (tubeError Ψ j A R) atTop (𝓝 0) := by
  have d := a.tubeField_cont c
  have k : IsCompact (Icc (-1:ℝ) 1 ×ˢ angularCell) := isCompact_Icc.prod angularBox_compact
  obtain ⟨B,bd⟩ := k.exists_bound_of_continuousOn d.continuousOn
  let f (Λ : ℝ) (p : BoxPoint) :=
    ‖tubeField Ψ j A (offsetPoint Λ p) - tubeField Ψ j A (0,p.2)‖
  have z : (∫ _ in normalBox R, (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← z]
  refine tendsto_integral_filter_of_norm_le_const (F := f) (f := fun _ => (0:ℝ))
    (μ := volume.restrict (normalBox R)) ?_ ⟨B+B,?_⟩ ?_
  · exact .of_forall fun Λ => (((d.comp (offsetPoint_cont Λ)).sub
      (d.comp (continuous_const.prodMk continuous_snd))).norm).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop R] with Λ p l
    filter_upwards [ae_restrict_mem (normalBox_meas R)] with z hz
    have e : |z.1/Λ| ≤ 1 := by
      rw [abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
      exact (abs_le.mpr hz.1).trans l
    unfold f
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (bd _ ⟨abs_le.mp e,turnBox_sub hz.2⟩)
      (bd _ ⟨by norm_num,turnBox_sub hz.2⟩))
  filter_upwards with p
  have h := ((d.continuousAt.tendsto.comp (offsetPoint_lim p)).sub
    (tendsto_const_nhds (x := tubeField Ψ j A (0,p.2)))).norm
  rwa [sub_self,norm_zero] at h

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
