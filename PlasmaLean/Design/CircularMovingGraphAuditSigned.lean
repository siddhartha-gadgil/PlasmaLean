/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOriented
public import PlasmaLean.Design.CircularMovingGraphAuditReading
public import PlasmaLean.Design.CircularMovingGraphAuditFixed

/-! # Opposite signed toroidal currents in the corrected equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace Meridian

open scoped Classical

variable {i o : CurvedFace} {K U V D W : Set Space} {l μ p q b C : ℝ}
    {j : Jet K 0} {A B G E : Map3} {v : TraceVacuum l j A B G E}
    {H : Space → Space} {Ψ : Space ≃ₜ Space}
    (u : WallData v H μ p q b i o U V D W Ψ C)

/-- The calibrated signed circulation is the same at the two rims.
The oriented jump on each sheet is stated separately in current units. -/
def Signed (μ τ : ℝ) : WallConclusion := fun v H i o Ψ _ _ =>
  let L := torusMap v.R v.z
  let M := torusMap v.S v.w
  let Z := H + v.correction.Y
  Stress.ZeroPeriod L v.F ∧ Stress.ZeroPeriod M Z ∧
  ∃ σ η I : ℝ, Oriented L Ψ i σ ∧ Oriented M Ψ o η ∧ |I| ∈ Ioo 0 τ ∧
    (∀ φ ψ, σ * Stress.meridional L v.G φ = η * Stress.meridional M v.G ψ) ∧
    ∀ φ, σ * (Stress.meridional L v.G φ - Stress.meridional L v.F φ) / μ = I ∧
      η * (Stress.meridional M Z φ - Stress.meridional M v.G φ) / μ = -I

include u in
theorem signed {τ : ℝ}
    (small : ∀ φ, |Stress.meridional (torusMap v.R v.z) v.G φ / μ| ∈ Ioo 0 τ)
    (outer : Stress.ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y)) :
    Signed μ τ v H i o Ψ W C := by
  obtain ⟨σ,a⟩ := i.flux_orientation
  obtain ⟨η,d⟩ := o.flux_orientation
  have eq := shell_period u (σ := σ) (η := η) a d
  have first := core_period u
  refine ⟨first,outer,σ,η,σ * Stress.meridional (torusMap v.R v.z) v.G 0 / μ,
    oriented u.reg u.first a,oriented u.reg u.last d,?_,eq,?_⟩
  · rw [mul_div_assoc,abs_mul,a.1,one_mul]
    exact small 0
  intro φ
  have fi : Stress.meridional (torusMap v.R v.z) v.F φ = 0 := first φ
  have fo : Stress.meridional (torusMap v.S v.w) (H + v.correction.Y) φ = 0 := outer φ
  rw [fi,fo,sub_zero,zero_sub,mul_neg,neg_div,eq φ φ,eq 0 φ]
  exact ⟨rfl,rfl⟩

end Meridian

/-- One common finite-coil family has the stated signed currents on the
corrected pressure surfaces together with the finite energy inequality. -/
theorem coil_wall_signed (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    VesselFamily μ p q τ b (fun v H i o Ψ W C =>
      Meridian.Signed μ τ v H i o Ψ W C ∧ FiniteComparison μ p q v H i o Ψ W C) := by
  apply vessel_family μ p q τ b hp pq qh pt pb
  intro K l j A B D E v H i o Ψ W U V Z C u _ small outer _
  exact ⟨Meridian.signed u small outer,
    fun _ pe => Reduced.trial_charts u hp.le (qh.trans pq).le qh.le pe⟩


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
