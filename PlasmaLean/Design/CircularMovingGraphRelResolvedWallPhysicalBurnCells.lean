/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastPulse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityYield
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureNominal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteCounts

/-! # Local phase convergence controls complete momentum cells -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
open Stability (AtTime CellsClose homogeneous slabMeasure homogeneous_lp)
variable {Y : ℝ → RelJump.Square} {D : Set Space} {t B : ℝ}
    {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}

/-- Transfer the strong phase error on a region of agreement to the slab. -/
theorem at_time {U : ℝ → Space → Cell} {f : Species.Phase → ℝ}
    (md : MeasurableSet D) (a : ∀ᵐ z ∂Species.ν, z.1 ∈ D → Y t z = value Z t z.2)
    (e : Bound (f - ⇑(Y t)) η) (h : ∀ᵐ x, ∀ᵐ p ∂Species.μ, f (x, p) = U t x p) :
    AtTime U Z D L (η^2) t := by
  have m : MemLp f 2 Species.ν := by
    simpa using e.mem.add (Lp.memLp (Y t))
  refine ⟨f,m,h.mono fun _ q => q.mono fun _ j => j.symm,?_⟩
  have i := (memLp_two_iff_integrable_sq e.mem.aestronglyMeasurable).mp e.mem
  refine le_trans ?_ ((setIntegral_le_integral (s:=D ×ˢ allSlots L) i
    (ae_of_all _ fun _ => sq_nonneg _)).trans e.integral)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a, ae_restrict_mem
    (show MeasurableSet (D ×ˢ allSlots L) from
      md.prod (MeasurableSet.prod .univ measurableSet_closedBall))] with z h k
  rw [Pi.sub_apply,h k.1]; rfl

/-- The passage from phase density to cells uses the same Cauchy
estimate as the large-geometry argument, here for all-space traces. -/
theorem local_cells (r : Physical d L hi α K)
    (h : AtTime r.cells Z D L B t)
    (ref : ReferenceCell v.a (gate b hi) b.P 10 L Z V) (fd : volume D ≠ ⊤)
    (ht : t ∈ Icc 0 10) :
    CellsClose r.cells V D t (Species.μ.real (allSlots L)*B) := by
  obtain ⟨f,m,e,g⟩ := h
  have j := (m.restrict (D ×ˢ allSlots L)).sub (homogeneous_lp ref fd t)
  have i := (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j
  change Integrable (fun z => (f z - homogeneous Z t z)^2) (slabMeasure D L) at i
  have a : slabMeasure D L = (volume.restrict D).prod (Species.μ.restrict (allSlots L)) :=
    (Measure.prod_restrict _ _).symm
  rw [a] at i g
  rw [integral_prod _ i] at g
  let M := Species.μ.real (allSlots L)
  have k : ∀ᵐ x ∂volume.restrict D, ‖r.cells t x - V t‖^2 ≤
      M * (∫ y in allSlots L, (f (x,y) - homogeneous Z t (x,y))^2 ∂Species.μ) := by
    filter_upwards [ae_restrict_of_ae e,i.prod_right_ae] with x hx jx
    apply Stability.cell_norm (f:=fun y => f (x,y) - homogeneous Z t (x,y)) _ _ jx
    · filter_upwards [Lp.coeFn_sub (r.cells t x) (V t),hx,ref.agrees _ ht] with y a b c
      rw [a,Pi.sub_apply,b,c]; rfl
    filter_upwards [Lp.coeFn_sub (r.cells t x) (V t),r.traces.support t x,ref.cap _ ht]
      with y a b c l
    have n : y.2 ∉ closedBall (0:Space) L := fun j => l ⟨mem_univ _,j⟩
    rw [a,Pi.sub_apply,b n,c n,sub_self]
  have mg := i.integral_prod_left.const_mul M
  have sm : StronglyMeasurable (r.cells t) :=
    r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have ju : IntegrableOn (fun x => ‖r.cells t x - V t‖^2) D := by
    refine mg.mono' ((sm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [k] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨ju,(integral_mono_ae ju mg k).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left g ENNReal.toReal_nonneg

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
