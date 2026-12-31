/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeHotPair

/-! # Integrable fuel kinetic energy and its control of the raw birth score -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Rel.Kernel.Local

variable {P : Parameters} {T : ℝ} {U : Cell}

def fuelHeat (U : Cell) :=
  Inventory.read 0 (shellK Collision.D) U + Inventory.read 1 (shellK Collision.T) U

theorem read_integrable (i : Fin 6) {g : Space → ℝ} (c : Continuous g)
    (s : Exterior.confined L U) : Integrable (fun z => U (i,z) * g z) volume := by
  have j : Integrable (fun z => U (i,z)) volume :=
    Measure.ae_count_iff.mp (L1.integrable_coeFn U).prod_right_ae i
  obtain ⟨C,k⟩ := (isCompact_closedBall (0:Space) L).exists_bound_of_continuousOn c.continuousOn
  apply (j.norm.mul_const C).mono' (j.aestronglyMeasurable.mul c.aestronglyMeasurable)
  filter_upwards [species_ae s i] with z a
  rw [Pi.mul_apply,norm_mul]
  by_cases h : z ∈ closedBall (0:Space) L
  · exact mul_le_mul_of_nonneg_left (k _ h) (norm_nonneg _)
  simp [a h]

theorem heat_nonneg (h : Box T U) (i : Fin 6) (m : ℝ) :
    0 ≤ Inventory.read i (shellK m) U :=
  integral_nonneg_of_ae ((species_ae h i).mono fun _ p => mul_nonneg p.1 (shellK_nonneg ..))

theorem raw_excess (r : Packed P T L U) :
    rawScore P bornK U ≤ 3500 * rawScore P 1 U + P.K *
      (55.584 * (rawCount U 0 * rawCount U 1) + 0.7965 *
        (Inventory.read 0 (shellK Collision.D) U * rawCount U 1 +
          rawCount U 0 * Inventory.read 1 (shellK Collision.T) U)) := by
  let x := fun p : Space => U (0,p)
  let y := fun p : Space => U (1,p)
  let v := fun p : Space => x p * shellK Collision.D p
  let w := fun p : Space => y p * shellK Collision.T p
  have i : Integrable x volume := Measure.ae_count_iff.mp (L1.integrable_coeFn U).prod_right_ae 0
  have j : Integrable y volume := Measure.ae_count_iff.mp (L1.integrable_coeFn U).prod_right_ae 1
  have l : Integrable v volume := read_integrable 0
    (shellK_smooth Collision.positive.1).continuous r.support
  have k : Integrable w volume := read_integrable 1
    (shellK_smooth Collision.positive.2.1).continuous r.support
  let A := pairDensity (scaledRate P.c P.q) x y
  have a : Integrable A (volume.prod volume) := (scaledRate_bound P.hc P.q).integrable i j
  have h := integral_mono_ae ((born_bounded P).integrable i j)
    ((a.const_mul 3500).add ((((i.mul_prod j).const_mul 55.584).add
      (((l.mul_prod j).add (i.mul_prod k)).const_mul 0.7965)).const_mul P.K))
  refine le_trans (h ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (species_ae r.box 0),
      Measure.quasiMeasurePreserving_snd.ae (species_ae r.box 1)] with z q s
    have b := mul_le_mul_of_nonneg_right (excess_weight P z) (mul_nonneg q.1 s.1)
    simp only [A,pairDensity,Pi.add_apply,v,w,x,y,Operation.fuelK] at *
    linarith only [b]
  · rw [integral_add' (a.const_mul 3500) ((((i.mul_prod j).const_mul 55.584).add
      (((l.mul_prod j).add (i.mul_prod k)).const_mul 0.7965)).const_mul P.K),
      integral_const_mul,integral_const_mul,integral_add' ((i.mul_prod j).const_mul _)
      (((l.mul_prod j).add (i.mul_prod k)).const_mul _),integral_const_mul,
      integral_const_mul,integral_add' (l.mul_prod j) (i.mul_prod k),
      integral_prod_mul x y,integral_prod_mul v y,integral_prod_mul x w]
    rw [rawScore,mul_one]
    exact le_rfl

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
