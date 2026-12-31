/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCells

/-! # Uniform control of local fusion readings from strong relaxation -/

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
variable {A R n : ℝ} {z : Zone v.a c n} {s : ℝ} {U : Set Space}

/-- Price of the event counter for an L² phase error, simultaneous on
all measurable subregions of the comparison region. -/
def yieldPrice (b : Family J x (Spatial.chargeUnit ε) M 10)
    {F : ℝ} (hi : Rel.Collision.A + 7000 ≤ F) (L : ℝ) (D : Set Space) :=
  Real.sqrt (volume.real D * ((Stability.cost (gate b hi) v.a.p b.P 1 : ℝ)^2 *
    Species.μ.real (allSlots L)))

theorem rate_error (r : Physical d L hi α K)
    (cfg : Settings (gate b hi) b.P A R L c) (cov : (inventory z).Cover A R)
    (fd : volume D ≠ ⊤) (ht : t ∈ Icc 0 10)
    (a : ∀ᵐ y ∂Species.ν, y.1 ∈ D → Y t y = value (inventory z).profile t y.2)
    {f : Species.Phase → ℝ} (e : Bound (f - ⇑(Y t)) η)
    (h : ∀ᵐ x, ∀ᵐ p ∂Species.μ, f (x, p) = r.cells t x p) (mu : MeasurableSet U)
    (sub : U ⊆ D) :
    |Stability.count v.a.p b.P r.cells U t -
      volume.real U * (n * (Rel.Kernel.rates z.fit v.a.ht z.d).rate t)| ≤
      yieldPrice b hi L D * η := by
  have fu := ne_top_of_le_ne_top fd (measure_mono sub)
  have k := local_cells r (at_time mu (a.mono fun _ g l => g (sub l)) e h)
    (cfg.ref cov le_rfl) fu ht
  have m : StronglyMeasurable (r.cells t) :=
    r.traces.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have q := k.observe m (Stability.reading_lip (observable_one b.P) (gate b hi) v.a.p)
  have c (u : Space) : Operation.Covered b.P (gate b hi) L (r.cells t u) :=
    Stability.covered cfg ⟨r.traces.box t u,r.traces.fuel t u,r.traces.support t u⟩
  simp only [fun u => Stability.reading_eq (c u) v.a.p 1,
    Stability.reading_eq (Stability.reference cfg cov ht) v.a.p 1] at q
  have j := q.total fu
  rw [← Operation.reference_events (inventory z) cfg.hc cfg.hq ht, ← Real.norm_eq_abs]
  have i := (Stability.count_int (b:=v.a.p) r.packed_cells fu ht).2 t
  change ‖∫ a in U, Operation.events v.a.p b.P (r.cells t a) -
    Operation.events v.a.p b.P ((inventory z).cell t)‖ ≤ _ at j
  rw [integral_sub i (integrableOn_const fu),setIntegral_const,smul_eq_mul] at j
  refine j.trans ?_
  have p := e.nonneg
  unfold yieldPrice
  conv_rhs => rw [← Real.sqrt_sq p, ← Real.sqrt_mul (by positivity)]
  simp only [mul_assoc]
  gcongr

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
