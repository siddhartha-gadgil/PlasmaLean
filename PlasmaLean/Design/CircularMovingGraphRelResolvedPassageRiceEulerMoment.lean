/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerContinuous

/-! # Radial moments and a continuous pulse-time gate -/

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

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

theorem angular {k : Preparation} (j : Chart A X) (x : Zone k c 1)
    (i : Fin 4) (σ : ℝ) (c : Continuous g) :
    flux j x i σ g =
      ∫ q in Gross.angles, ∫ t in I, ∫ p, ‖Gross.normal X q‖ *
        (max (j.speed i σ ((t,p),q)) 0 * g (t,X q,p)) ∂Gross.phase x i t := by
  have h : Continuous (fun z => faceWeight x X i z *
      (max (j.speed i σ z) 0 * g (Chart.mark X z))) :=
    (faceWeight_cont x i j.smooth).mul
      ((j.speed_cont.max continuous_const).mul (c.comp j.mark_cont))
  have a := incident_int (block_compact x i) h
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at a
  rw [flux,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ a]
  apply integral_congr_ae
  filter_upwards with q
  have u : Continuous (fun t : ℝ × Space => ‖Gross.normal X q‖ *
      (max (j.speed i σ (t,q)) 0 * g (t.1,X q,t.2))) :=
    continuous_const.mul (((j.speed_cont.comp
      (continuous_id.prodMk continuous_const)).max continuous_const).mul
        (c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))
  rw [← phase_fubini x i u]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [faceWeight,Chart.mark]
  rw [mul_assoc]

/-- The time-dependent and radial mark can be read directly on the same
physical phase density at the chart, with either orientation convention. -/
theorem radial (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (f : Set.range X ⊆ protectedSI v W w Λ) (i : Fin 4)
    {s : ℝ} (a : |σ| = 1) (b : |s| = 1)
    {φ : Space → ℝ} (c : Continuous φ) (k : IsotropicFlux.SymmetricWeight φ)
    {u : ℝ → ℝ} (l : Continuous u) :
    flux j x i σ (fun z => u z.1 * |φ z.2.2|) =
      ∫ q in Gross.angles, ∫ t in I, u t * oneWay i φ s (Gross.normal X q)
        (SI.phase (r.system.u i) t (X q)) := by
  rw [angular j x i σ (g:=fun z => u z.1 * |φ z.2.2|) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [r.phase_quiet h ht (f (mem_range_self q)) i,integral_const_mul,oneWay]
  have proj (V : Space) := SurfaceExit.projected (v:=v) x ht i V c k
  have p := proj ((-σ) • j.N q)
  have w := proj (s • Gross.normal X q)
  simp only [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_neg,a,b,j.unit,one_mul] at p w
  have e (p : Space) : max (j.speed i σ ((t,p),q)) 0 * (u t * |φ p|) =
      u t * (|φ p| * max (-σ * ⟪SI.speed i p,j.N q⟫) 0) := by
    dsimp [Chart.speed]
    ring
  simp only [e,integral_const_mul,p,w]
  ring

theorem momentum (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (f : Set.range X ⊆ protectedSI v W w Λ) (i : Fin 4)
    {s : ℝ} (a : |σ| = 1) (b : |s| = 1)
    {φ : Space → ℝ} (c : Continuous φ) (k : IsotropicFlux.SymmetricWeight φ) :
    flux j x i σ (fun z => |φ z.2.2|) = r.transfer X i φ s I := by
  simpa only [one_mul,Measurement.transfer] using
    radial j r h f i a b c k (continuous_const (y:=(1:ℝ)))

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
