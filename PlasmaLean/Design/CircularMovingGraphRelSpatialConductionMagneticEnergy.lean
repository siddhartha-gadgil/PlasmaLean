/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticVolume

/-! # Lower bounds for the magnetic energy integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable (tube : MagneticTube d r Λ)
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

private theorem compact_back_integrable {F : Space → Space} {S U T : Set Space}
    {a δ : ℝ} (p : 0 < δ) (cp : IsCompact S) (incl : S ⊆ U)
    (sub : T ⊆ Dilation.back δ ⁻¹' S) (cf : ContinuousOn F U) :
    IntegrableOn (fun z => ‖a • F (Dilation.back δ z)‖^2) T := by
  have cp' : IsCompact (Dilation.back δ ⁻¹' S) := by
    have k := cp.image (show Continuous (fun x : Space => δ • x) by fun_prop)
    rw [congrFun (image_eq_preimage_of_inverse (inv_smul_smul₀ p.ne')
      (smul_inv_smul₀ p.ne')) S] at k
    exact k
  have cb : Continuous (Dilation.back δ) := by unfold Dilation.back; fun_prop
  have h := cf.comp cb.continuousOn
      (show MapsTo (Dilation.back δ) (Dilation.back δ ⁻¹' S) U from fun _ hz => incl hz)
  have c := ((continuousOn_const (c := a)).smul h).norm.pow 2
  have hi := (c.integrableOn_compact (μ:=volume) cp').mono_set sub
  exact hi

include tube in
/-- Squared SI field is integrable on the entire open tube, by
agreement with the smooth vacuum field on the closed core. -/
theorem MagneticTube.integrable (h : run.Undisturbed)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    IntegrableOn (fun z => ‖run.system.B t z‖^2) (axisTube r Λ) := by
  have sub : axisTube r Λ ⊆ Dilation.back (SI.light*Λ) ⁻¹' closure (core d.v.R d.v.z) :=
    fun _ hz => subset_closure (tube.quiet hz).1
  have q := compact_back_integrable (a := magneticUnit ε) (mul_pos light_pos tube.scale)
    d.v.dom.ci d.v.dom.first sub d.v.coreVac.contDiffOn.continuousOn
  refine q.congr_fun ?_ tube.op.measurableSet
  intro z hz
  dsimp only
  classical
  have m : Dilation.back (SI.light*Λ) z ∈ core d.v.R d.v.z := (tube.quiet hz).1
  rw [(h.2 t ht z (tube.quiet hz).2).2,TraceVacuum.field,piecewise_eq_of_mem _ _ _ m]

include tube in
/-- Integrating the square of the magnetic field gives a bound
quadratic in amplitude and cubic in physical size, at every time.
Multiplication by 1/(2μ₀) converts this integral to magnetic energy. -/
theorem MagneticTube.squared_field (he : 0 < ε) (h : run.Undisturbed)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    (SI.light*Λ)^3 * volume.real (thickening r mirrorAxis) * (magneticUnit ε * (d.l/2))^2 ≤
    ∫ z in axisTube r Λ, ‖run.system.B t z‖^2 := by
  have finite : volume (axisTube r Λ) < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have v := tube.volume_pos
    rw [measureReal_def,e,ENNReal.toReal_top] at v
    exact lt_irrefl _ v
  rw [← axis_volume _ tube.scale,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const finite.ne)
    (tube.integrable run h t ht) tube.op.measurableSet ?_
  intro z hz
  have p := magnetic_positive he
  have q := d.wall.pressure.1
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [(h.2 t ht z (tube.quiet hz).2).2,norm_smul,Real.norm_of_nonneg p.le]
  exact (mul_lt_mul_of_pos_left (tube.lower z hz) p).le

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
