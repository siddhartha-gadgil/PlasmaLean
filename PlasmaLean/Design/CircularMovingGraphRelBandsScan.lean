/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsSheets

/-! # The amount observed from the poloidal centres covering one point -/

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


def hit (P : Fin 4 → ℝ → Space) (R d : ℝ) (f : Space → ℝ) (i : Fin 4)
    (v : ℝ) (x : Space) :=
  (closedBall (d • P i v) R).indicator f x

def scan (P : Fin 4 → ℝ → Space) (R d : ℝ) (f : Space → ℝ) (x : Space) :=
  ∑ i, ∫ v in window, hit P R d f i v x

theorem hit_range (n : 0 ≤ f x) (i : Fin 4) (v : ℝ) :
    hit P R d f i v x ∈ Icc 0 (f x) := by
  unfold hit
  by_cases h : x ∈ closedBall (d • P i v) R
  · rw [indicator_of_mem h]
    exact ⟨n,le_rfl⟩
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,n⟩

theorem hit_time (l : Cover Ψ j R K P) (d : ℝ) (f : Space → ℝ) (x : Space) (i : Fin 4) :
    IntegrableOn (fun v => hit P R d f i v x) window := by
  let E := {v | dist x (d • P i v) ≤ R}
  have m : MeasurableSet E := (isClosed_le
    (continuous_const.dist ((l.cont i).const_smul d)) continuous_const).measurableSet
  have j : IntegrableOn (fun _ : ℝ => f x) window :=
    integrableOn_const (isCompact_Icc.measure_ne_top)
  exact j.indicator m

theorem scan_nonneg (n : 0 ≤ f x) : 0 ≤ scan P R d f x :=
  Finset.sum_nonneg (fun i _ => integral_nonneg (fun v => (hit_range n i v).1))

theorem seen (l : Cover Ψ j R K P) (pd : 1 ≤ d) (n : 0 ≤ f x)
    (m : x ∈ sheetBand Ψ j d 13) (k : |x 1| ≤ 2) :
    f x ≤ d * scan P R d f x := by
  obtain ⟨V,sub,a,b,h⟩ := l.many d pd x m k
  have j (i) (_ : i ∈ Finset.univ) := hit_time l d f x i
  have t (v : ℝ) : 0 ≤ ∑ i, hit P R d f i v x :=
    Finset.sum_nonneg fun i _ => (hit_range n i v).1
  have w : IntegrableOn (fun v => ∑ i, hit P R d f i v x) window := integrable_finsetSum _ j
  have s : (∫ _ in V, f x) ≤ scan P R d f x := by
    unfold scan
    rw [← integral_finsetSum _ j]
    refine (integral_mono_ae (integrableOn_const
      (measure_ne_top_of_subset sub isCompact_Icc.measure_ne_top))
      (w.mono_set sub) ?_).trans
      (setIntegral_mono_set w (ae_of_all _ t) (ae_of_all _ fun _ => @sub _))
    filter_upwards [ae_restrict_mem a] with v hv
    obtain ⟨i,hi⟩ := h v hv
    refine le_trans ?_ (Finset.single_le_sum
      (f:=fun i => hit P R d f i v x) (fun i _ => (hit_range n i v).1) (Finset.mem_univ i))
    exact le_of_eq (indicator_of_mem (mem_closedBall.mpr hi) f).symm
  rw [setIntegral_const,b,smul_eq_mul] at s
  have e : 0 < d := zero_lt_one.trans_le pd
  exact (inv_mul_le_iff₀ e).mp s


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
