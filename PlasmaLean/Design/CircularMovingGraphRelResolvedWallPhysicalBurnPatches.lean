/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnConvergence
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnSeed
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLocalize

/-! # Use stationary radial histories on the unchanged regions -/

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

/-- No inward propagation collar is removed. Only a change to the
initial data matters for the comparison. -/
theorem Chamber.patch (g : Chamber d L hi)
    (cfg : Settings (gate b hi) b.P A R L c) (cov : (inventory z).Cover A R)
    (m : MeasurableSet D) (fd : volume D ≠ ⊤)
    (seed : ∀ u ∈ D, ∀ p, radialSeed x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w / Λ))) (u, p) = value (inventory z).profile 0 p)
    (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ U ⊆ D, MeasurableSet U → ∀ t ∈ Icc (0 : ℝ) 10,
        |Stability.burn v.a.p b.P r.cells U t - volume.real U * (n * z.s.burn t)| < η := by
  obtain ⟨Y,y⟩ := g.limit
  exact g.controlled.burn y cfg cov fd
    (g.localize y (cfg.ref cov le_rfl) m (ae_of_all _ fun _ k => seed _ k _)) e

/-- Cumulative events in a survey cut of the two pressure regions. -/
def interior (v : Device τ β) (Λ : ℝ) (P : Parameters) (U : ℝ → Space → Cell)
    (D : Set Space) (t : ℝ) :=
  Stability.burn v.a.p P U (D ∩ scaledInner v.v Λ) t +
  Stability.burn v.a.p P U (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) t

/-- A common scattering threshold works for all cuts disjoint from
the correction and all observation times simultaneously. -/
theorem Chamber.cuts (g : Chamber d L hi) (cover : Covers b y) (fl : L ≤ F)
    (mw : MeasurableSet W) (e : 0 < η) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      ∀ D : Set Space, MeasurableSet D → D ⊆ (expand Λ W)ᶜ →
        ∀ t ∈ Icc (0 : ℝ) 10,
          |interior v Λ b.P r.cells D t - referenceYield x y Λ D t| < η := by
  obtain ⟨a⟩ := radials b cover g.room fl hi
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  have i := Sharp.inner_meas v Λ
  have o := (Sharp.outer_meas v Λ).diff i
  have l := g.patch a.cfg a.shared.inner (m.inter i)
    (ne_top_of_le_ne_top (Sharp.inner_finite v d.length) (measure_mono inter_subset_right))
    (fun _ h => core_seed d _ h.2 h.1) (half_pos e)
  have k := g.patch a.cfg a.shared.outer (m.inter o)
    (ne_top_of_le_ne_top (Sharp.shell_finite v d.length) (measure_mono inter_subset_right))
    (fun _ h => shell_seed d _ h.2 h.1) (half_pos e)
  filter_upwards [l,k] with α p q K r D md sub t ht
  have u := p r _ (inter_subset_inter_left _ sub) (md.inter i) t ht
  have v' := q r _ (inter_subset_inter_left _ sub) (md.inter o) t ht
  rw [one_mul] at u
  rw [interior,referenceYield,add_sub_add_comm]
  exact (abs_add_le ..).trans_lt ((add_lt_add u v').trans_eq (add_halves η))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
