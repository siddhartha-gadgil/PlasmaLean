/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteSample

/-! # Field bounds throughout the vessel for one selected pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Relaxation Relaxation.Aperture
variable {τ b c a ρ Bmax Emax η H h δ : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}

/-- The electric and magnetic ceilings are root-mean-square throughout
the vessel, uniformly in time. A pointwise magnetic bound holds on the
protected tube and off a single exceptional set of fraction less than η. -/
structure Whole (w : Sample d x y a α draw) (ρ H h δ Emax Bmax η minD z f : ℝ) : Prop where
  size : minD < SI.light*w.Λ
  pressure : w.Z / (SI.light*w.Λ) < z
  force : w.F / (SI.light*w.Λ) < f
  scan : Scan w.run H h δ
  pulse : Coupled a ρ Bmax w.plan w.run (w.observer.history w.run)
  exterior : Exterior a (Bmax/2) η d w.run
  mean : MeanFields a Emax Bmax w.run

theorem whole (ha : 1 ≤ a) (p : 0 < η) (pe : 0 < Emax) (pm : 0 < Bmax)
    (cap : ∀ Λ z, ‖d.launchField a Λ z‖ < Bmax/2 ∧ ‖d.incidentField a Λ z‖ < Bmax/2 ∧
      ‖d.launchField a Λ z - d.incidentField a Λ z‖ < Bmax/2)
    (u : ∀ minD e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
      Experiment d a ρ Bmax H h δ x y d.markedCuts α draw minD e m z f)
    (minD : ℝ) {z f : ℝ} (pz : 0 < z) (pf : 0 < f) :
    ∃ w : Sample d x y a α draw, Whole w ρ H h δ Emax Bmax η minD z f := by
  obtain ⟨J,j⟩ := eventually_atTop.1 (layer_small d p)
  have q := positive_vessel d
  obtain ⟨P,P₀,R,N,Q,L,C,Λ,s,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,k,e,m,i,l,plan,g,o,r,b,c,v⟩ :=
    u (max minD J) (volume.real d.W * Emax^2) (volume.real d.W * (Bmax/2)^2) z f
      (by positivity) (by positivity) pz pf
  let w : Sample d x y a α draw :=
    ⟨P,P₀,R,N,Q,L,C,Λ,s,B,lo,hi,E₀,B₀,Z,F,hc,hq,ql,plan,g,o,r,b⟩
  have pa := zero_lt_one.trans_le ha
  have t := j _ (le_trans (le_max_right _ _) k.le) a pa
  exact ⟨w,(lt_of_le_of_lt (le_max_left _ _) k),i,l,c,v,
    exterior pa b.protected_core (cap Λ) t,mean_fields b ha (fun z => (cap Λ z).1) e m⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
