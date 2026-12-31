/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronSlice

/-! # Relativistic free flight as a strongly continuous translation -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

theorem speed_cont : Continuous speed := (Average.V_smooth (masses_pos 5)).continuous

theorem shift_cont (t : ℝ) : Continuous (shift t) :=
  (continuous_fst.add ((continuous_const (y:=t)).smul (speed_cont.comp continuous_snd))).prodMk
    continuous_snd

theorem shift_mp (t : ℝ) : MeasurePreserving (shift t) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure Space)).skew_product
    (μc:=volume) (μd:=volume)
    (g:=fun p x : Space => x + t • speed p)
    (continuous_snd.add ((continuous_const (y:=t)).smul (speed_cont.comp continuous_fst))).measurable
    (ae_of_all _ fun p => (measurePreserving_add_right _ (t • speed p)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

def move (t : ℝ) : Cloud →ₗᵢ[ℝ] Cloud :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (shift_mp (-t))

theorem move_ae (t : ℝ) (V : Cloud) :
    ⇑(move t V) =ᵐ[volume] V ∘ shift (-t) := Lp.coeFn_compMeasurePreserving V (shift_mp (-t))

theorem move_cont : Continuous (fun z : ℝ × Cloud => move z.1 z.2) := by
  let g := fun z : ℝ × Cloud => (⟨shift (-z.1),shift_cont _⟩ : C(Point,Point))
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : (ℝ × Cloud) × Point =>
      (q.2.1 + (-q.1.1) • speed q.2.2,q.2.2))
    have := speed_cont
    fun_prop
  exact continuous_snd.compMeasurePreservingLp hg (fun z => shift_mp (-z.1)) (by norm_num)

def flight (Z : ℝ → RelJump.Square) (t s : ℝ) := move (t-s) (neutron (Z s))

def cloud (Z : ℝ → RelJump.Square) (t : ℝ) := ∫ s in Ioc (0:ℝ) t, flight Z t s

theorem flight_int (j : IntegrableOn Z (Ioc 0 t)) :
    IntegrableOn (flight Z t) (Ioc 0 t) := by
  have c : Continuous (fun s : ℝ => t-s) := by fun_prop
  have b := neutron_cont.comp_aestronglyMeasurable j.aestronglyMeasurable
  have q := c.aestronglyMeasurable.prodMk b
  have m := move_cont.comp_aestronglyMeasurable q
  apply j.norm.mono' m
  filter_upwards with s
  change ‖move (t-s) (neutron (Z s))‖ ≤ ‖Z s‖
  rw [LinearIsometry.norm_map]
  exact neutron_norm _

theorem cloud_error (i : IntegrableOn Z (Ioc 0 t)) (j : IntegrableOn V (Ioc 0 t)) :
    dist (cloud Z t) (cloud V t) ≤ ∫ s in Ioc (0:ℝ) t, dist (Z s) (V s) := by
  rw [cloud,cloud,dist_eq_norm,← integral_sub (flight_int i) (flight_int j)]
  have a : IntegrableOn (fun s => dist (Z s) (V s)) (Ioc 0 t) := by
    simp only [dist_eq_norm]; exact (i.sub j).norm
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((flight_int i).sub (flight_int j)).norm a ?_)
  intro s
  change ‖flight Z t s - flight V t s‖ ≤ dist (Z s) (V s)
  rw [← dist_eq_norm,flight,flight,(move (t-s)).isometry.dist_eq]
  exact neutron_dist _ _

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
