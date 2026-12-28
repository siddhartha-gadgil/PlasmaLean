/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsCover

/-! # Covering a complete pressure sheet by a one-parameter family of patches -/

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


theorem cover (a : PhysicalFace Ψ j) (p : 0 < ρ)
    (s : PolarCover κ (range (movedPoint Ψ j)))
    (floor : ∀ q, ρ < √(r2 (movedPoint Ψ j q))) :
    ∃ P, Cover Ψ j (radius κ ρ) (reach κ ρ) P := by
  obtain ⟨F,l,e,g⟩ := s
  have zero (i : Fin 4) (v : ℝ) : F (param i v) 1 = 0 := by
    have h := g _ (param_good i v) 0
    simp only [transverse,cos_zero,sin_zero,mul_one,mul_zero,sub_zero,
      show (param i v).2 = meridians 0 i from rfl,(angle i).2,zero_pow (by norm_num : 2 ≠ 0)] at h
    exact sq_eq_zero_iff.mp h
  refine ⟨fun i v => F (param i v),?_,zero,?_,?_⟩
  · intro i
    exact l.continuousOn.comp_continuous (show Continuous (param i) by unfold param; fun_prop)
      (param_good i)
  · intro i v
    have m : F (param i v) ∈ range (movedPoint Ψ j) := by
      rw [e]
      exact mem_image_of_mem _ (param_good i v)
    obtain ⟨q,eq⟩ := m
    refine ⟨q,eq.symm,admits a p ⟨F,l,e,g⟩ ?_ (floor q)⟩
    rw [eq,zero]
  intro d pd x hx hx₁
  have dp := zero_lt_one.trans_le pd
  obtain ⟨y,⟨q,rfl⟩,lt⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by norm_num : (0:ℝ) < 14)
      (by norm_num : (13:ℝ) < 14) _ hx)
  have q₀ : movedPoint Ψ j q ∈ range (movedPoint Ψ j) := mem_range_self q
  rw [e] at q₀
  obtain ⟨w,hw,eq⟩ := q₀
  have fl := floor q
  dsimp only at lt
  rw [← eq] at fl lt
  obtain ⟨V,u,m,c,f⟩ := near_interval pd hw.1
  refine ⟨V,u,m,c,fun v hv => ?_⟩
  have b : (0:ℝ) ∈ Icc 0 π := ⟨le_rfl,pi_pos.le⟩
  obtain ⟨i,hi⟩ := meridian_dist p dp (by norm_num : (0:ℝ)<14) b l hw
    (g w hw 0) fl.le lt.le (u hv) (f v hv)
  refine ⟨i,?_⟩
  have pr : param i v = (v,meridians 0 i) := by
    rw [param,min_eq_left (u hv).2,max_eq_right (u hv).1]
  rw [pr]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (spanCost_pos _ p (by norm_num)).le)
  simp only [transverse,cos_zero,sin_zero,mul_one,mul_zero,sub_zero]
  linarith


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
