/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactNull

/-! # Linear expected layer occupation for the physical thermal trajectories -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Grazing

theorem phase_finite (x : Zone v.a c 1) (i : Fin 4) :
    (∫⁻ t in I, Gross.phase x i t univ) ≠ ⊤ := by
  have k : Integrable (Gross.density x i) volume :=
    (Gross.density_cont x i).integrable_of_hasCompactSupport (Gross.density_support x i)
  rw [Measure.volume_eq_prod] at k
  have l := hasFiniteIntegral_iff_eNorm.mp k.hasFiniteIntegral
  rw [lintegral_prod _ k.eNorm.aemeasurable] at l
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ l
  refine lintegral_mono' Measure.restrict_le_self ?_
  intro t
  dsimp only [Gross.phase]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lintegral_mono
  intro p
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq (by simp [←Real.norm_eq_abs])

end Grazing

namespace Measurement
open Grazing
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem layer_bound (a : Cuts.Regular A)
    (q : closure A ⊆ protectedSI v W w Λ)
    {i : Fin 4} {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Process D r.system i P) :
    ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫⁻ z, dwell (thickening δ (frontier A)) z ∂P)
      ≤ ENNReal.ofReal (C*δ) := by
  obtain ⟨K,p,k⟩ := a.layer
  obtain ⟨e,v,b⟩ := a.bd.isCompact_closure.exists_cthickening_subset_open protectedSI_open q
  let m := ∫⁻ t in I, Gross.phase x i t univ
  refine ⟨K*m.toReal,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds v),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (one_pos : (0:ℝ) < 1))]
    with δ (j : 0 < δ) (l : δ < e) (d : δ < 1)
  let A' := thickening δ (frontier A)
  have me : MeasurableSet A' := isOpen_thickening.measurableSet
  have sub : A' ⊆ protectedSI _ _ _ _ := (thickening_subset_cthickening _ _).trans
    ((cthickening_mono l.le _).trans ((cthickening_subset_of_subset _ frontier_subset_closure).trans b))
  have s := k δ ⟨j,d.le⟩
  have f : volume A' ≠ ⊤ := ne_of_lt (s.trans_lt ENNReal.ofReal_lt_top)
  refine (dwell_le g me).trans ?_
  rw [mul_right_comm,ENNReal.ofReal_mul (mul_pos p j).le,ENNReal.ofReal_toReal (phase_finite x i)]
  refine le_trans ?_ (mul_le_mul_left s m)
  unfold m
  rw [← lintegral_const_mul' _ _ f]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  rw [mul_comm (volume A'),← setLIntegral_const]
  apply setLIntegral_mono' me
  intro z hz
  rw [r.phase_quiet h ht (sub hz)]

theorem grazing_null (a : Cuts.Regular A) (b : Grazing.Along A)
    (q : closure A ⊆ protectedSI v W w Λ)
    {i : Fin 4} {P : Measure Gross.Tree.Kinetic.Book}
    (g : Gross.Tree.Kinetic.Dynamics D r.system i P) :
    P (Grazing.event A) = 0 := by
  obtain ⟨K,j⟩ := r.layer_bound h a q g.toProcess
  exact Grazing.event_null g b j

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
