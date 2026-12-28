/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarNonzero
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLinkedSI

/-! # Restoring amperes for the moving disk current probe -/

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
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


open Cuts

variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)

/-- Light-speed conversion of the tangential disk. Its normalized unit
mass contributes the factor `SI.light⁻²`. The normal integral is over the
light cone, so this reading is in amperes per meter. -/
def meterProbeSI (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) (t : ℝ) :=
  ∫ z : Space, disk Ψ j q t (Spatial.back z) / SI.light^2 *
    ⟪densitySI r t (z+(SI.light*Λ) • movedPoint Ψ j q),secondAxis Ψ j q⟫

/-- The arc lengths in meters yield the paired reading in amperes. -/
def meterPairSI (q : AnglePoint) (t : ℝ) :=
  ((SI.light*Λ)*‖poloidal w.Ψ w.i q‖) * meterProbeSI r w.Ψ w.i q t +
    ((SI.light*Λ)*‖poloidal w.Ψ w.o q‖) * meterProbeSI r w.Ψ w.o q t

def meridianProbeSI (φ : ℝ) := angularSum fun s => meterPairSI r (s,φ)

private theorem back_center (z p : Space) (Λ : ℝ) :
    Spatial.back (z+(SI.light*Λ) • p) = Spatial.back z + Λ • p := by
  rw [Spatial.back,Spatial.back,smul_add,smul_smul,inv_mul_cancel_left₀ light_pos.ne']

private theorem dilation (g : Space → ℝ) :
    (∫ z : Space, g (Spatial.back z)) = SI.light^3 * ∫ z : Space, g z := by
  unfold Spatial.back
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g light_pos.le,smul_eq_mul]
  simp [Space]

theorem meterProbeSI_eq (pe : 0 < ε) (a : PhysicalFace Ψ j)
    (q : AnglePoint) {t : ℝ} (ht : t ≤ T) :
    meterProbeSI r Ψ j q t = ε * electricUnit ε * SI.light * meterProbe r T Ψ j q t := by
  let g (x : Space) := disk Ψ j q t x *
    ⟪density r t (x+Λ • movedPoint Ψ j q),secondAxis Ψ j q⟫
  have eq : meterProbeSI r Ψ j q t =
      (ε * electricUnit ε / SI.light^2) * ∫ z : Space, g (Spatial.back z) := by
    unfold meterProbeSI
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [g]
    rw [density_restore r pe,back_center,real_inner_smul_left]
    ring
  have total : meterProbe r T Ψ j q t = ∫ x, g x := by
    unfold meterProbe
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have m := mt (disk_support (a.rotation q) ht (x := x)) hx
    rw [not_ne_iff.mp m,zero_mul]
  rw [eq,dilation,total]
  have p := light_pos
  field_simp

theorem meterPairSI_eq (pe : 0 < ε) (q : AnglePoint) {t : ℝ} (ht : t ≤ T) :
    meterPairSI r q t = currentFactor ε * Λ * meterPair r T q t := by
  rw [meterPairSI,meterPair,currentFactor,meterProbeSI_eq r pe (device_inner w) q ht,
    meterProbeSI_eq r pe (device_outer w) q ht]
  ring

theorem meridianProbeSI_eq (pe : 0 < ε) (φ : ℝ) {t : ℝ} (ht : t ≤ T) :
    meridianProbeSI r φ t = currentFactor ε * Λ * meridianProbe r T φ t := by
  unfold meridianProbeSI meridianProbe angularSum
  simp_rw [meterPairSI_eq r pe _ ht,integral_const_mul]

/-- The scaling of this two-face probe coincides with that of a winding
current. The exact relative response at each device scale therefore
retains a constant conversion factor. -/
theorem winding_ratio (pe : 0 < ε) (pl : 0 < Λ) (i : Fin w.n)
    (φ : ℝ) {t : ℝ} (ht : t ≤ T) :
    meridianProbeSI r φ t / w.windingAmp ε Λ i =
      pressureUnit / w.amps i * meridianProbe r T φ t := by
  rw [meridianProbeSI_eq r pe φ ht,Device.windingAmp,currentFactor,magneticUnit,← (units pe).1]
  by_cases p : w.amps i = 0
  · simp [p]
  have l := light_pos
  have e := electric_pos pe
  field_simp

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
