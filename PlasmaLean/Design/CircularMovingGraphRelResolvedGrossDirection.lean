/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossCharts

/-! # Opposite crossing rates agree for every even momentum weight -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

/-- Rate into the selected half-space. The sign selects a chart orientation. -/
def oneWay (i : Fin 4) (φ : Space → ℝ) (σ : ℝ) (n : Space) (μ : Measure Space) :=
  ∫ p, |φ p| * max (σ*⟪SI.speed i p,n⟫) 0 ∂μ

theorem phase_integrable {t : ℝ} (ht : t ∈ I) (i : Fin 4) {f : Space → ℝ}
    (c : Continuous f) : Integrable f (Gross.phase x i t) := by
  have u : Continuous (fun p : Space => Gross.density x i (t,p)) :=
    (Gross.density_cont x i).comp (continuous_const.prodMk continuous_id)
  have k : HasCompactSupport (fun p : Space => Gross.density x i (t,p)) := by
    refine HasCompactSupport.intro ((Gross.density_support x i).isCompact.image
      continuous_snd) ?_
    intro p j
    exact image_eq_zero_of_notMem_tsupport (x:=(t,p)) (fun b => j ⟨(t,p),b,rfl⟩)
  rw [Gross.phase,integrable_withDensity_iff u.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Gross.density_nonneg x i ht _)]
  exact (c.mul u).integrable_of_hasCompactSupport k.mul_left

theorem oneWay_equal {t : ℝ} (ht : t ∈ I) (i : Fin 4) {φ : Space → ℝ}
    (even : ∀ p, φ (-p) = φ p) (σ : ℝ) (n : Space) :
    oneWay i φ σ n (Gross.phase x i t) = oneWay i φ (-σ) n (Gross.phase x i t) := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  let f := fun p => |φ p| * max (σ*⟪SI.speed i p,n⟫) 0
  have k := (SI.pop_spherical x ht i e).integral_comp e.toHomeomorph.measurableEmbedding f
  rw [oneWay,oneWay,Gross.phase_eq x i ht,integral_smul_measure,integral_smul_measure]
  congr 1
  refine Eq.trans k.symm (integral_congr_ae ?_)
  filter_upwards with p
  change f (-p) = _
  have a : SI.speed i (-p) = -SI.speed i p := by
    simp [SI.speed,Capped.speedField,Capped.shellEnergy]
  simp only [f,a,even,inner_neg_left,mul_neg,neg_mul]

theorem oneWay_half {t : ℝ} (ht : t ∈ I) (i : Fin 4) {φ : Space → ℝ}
    (c : Continuous φ) (even : ∀ p, φ (-p) = φ p) {σ : ℝ} (s : |σ| = 1)
    (q : Gross.Angle) :
    oneWay i φ σ (Gross.normal X q) (Gross.phase x i t) =
      Gross.rateAt X i φ q (Gross.phase x i t) / 2 := by
  let n := Gross.normal X q
  have j (r : ℝ) : Integrable (fun p => |φ p| * max (r*⟪SI.speed i p,n⟫) 0)
      (Gross.phase x i t) :=
    phase_integrable ht i (c.abs.mul ((continuous_const.mul
      ((SI.speed_smooth i).continuous.inner continuous_const)).max continuous_const))
  apply eq_div_iff (by norm_num : (2:ℝ) ≠ 0) |>.mpr
  rw [mul_two,oneWay_equal (x:=x) ht i even σ n]
  have e := oneWay_equal (x:=x) ht i even σ n
  change oneWay i φ (-σ) n _ + oneWay i φ (-σ) n _ = _
  conv_lhs => lhs; rw [← e]
  rw [oneWay,oneWay,← integral_add (j σ) (j (-σ)),Gross.rateAt]
  apply integral_congr_ae
  filter_upwards with p
  rw [← mul_add,neg_mul,max_zero_add_max_neg_zero_eq_abs_self,abs_mul,s,one_mul]

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
