/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsJoint

/-! # Moving the slab integral to coordinates centred on the patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
open Conduction.Transit
namespace Bands

variable {κ : ℝ≥0} {ρ R K d : ℝ} {x n : Space} {q : Plane}
    {Ψ : Space ≃ₜ Space} {j : CurvedFace}

variable {P : Fin 4 → ℝ → Space} {z u : ℝ} {f : Space → ℝ}


theorem translate (l : Cover Ψ j R K P) (i : Fin 4) (v d z u : ℝ) (f : Space → ℝ) :
    (∫ x in strip z u, hit P R d f i v x) =
      ∫ x in Transit.patch R z u, f (x+d • P i v) := by
  let p := d • P i v
  have y : p 1 = 0 := by simp [p,PiLp.smul_apply,l.zero]
  have k : (fun x => x+p) ⁻¹' (strip z u ∩ closedBall p R) = Transit.patch R z u := by
    ext x
    simp only [strip,Transit.patch,mem_preimage,mem_inter_iff,mem_ofPred_eq,
      mem_closedBall,dist_eq_norm,PiLp.add_apply,y,add_zero,add_sub_cancel_right,sub_zero,and_comm]
  have a := (measurePreserving_add_right volume p).setIntegral_preimage_emb
    (MeasurableEquiv.addRight p).measurableEmbedding f (strip z u ∩ closedBall p R)
  rw [k] at a
  exact (setIntegral_indicator measurableSet_closedBall).trans a.symm

theorem scan_int (l : Cover Ψ j R K P) (d z u : ℝ)
    (m : Measurable f) (a : Integrable f) : IntegrableOn (scan P R d f) (strip z u) :=
  integrable_finsetSum _ fun i _ => (hit_joint l d z u m a i).integral_prod_right

theorem scan_eq (l : Cover Ψ j R K P) (d z u : ℝ)
    (m : Measurable f) (a : Integrable f) :
    (∫ x in strip z u, scan P R d f x) =
      ∑ i, ∫ v in window, ∫ x in Transit.patch R z u, f (x+d • P i v) := by
  unfold scan
  have b (i : Fin 4) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun x => ∫ v in window, hit P R d f i v x) (strip z u) :=
    (hit_joint l d z u m a i).integral_prod_right
  rw [integral_finsetSum _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_integral_swap (hit_joint l d z u m a i)]
  exact integral_congr_ae (.of_forall (fun v => translate l i v d z u f))


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
