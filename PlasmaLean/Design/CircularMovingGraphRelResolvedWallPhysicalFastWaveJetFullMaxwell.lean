/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullPropagate

/-! # The second-order Maxwell correction along arbitrary extended exposures -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
open Onset.Relaxation

/-- Free Maxwell propagation is retained inside the known dipole layer.
Its finite propagation time matters at order two in the magnetic field. -/
def dipoles (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) :=
  MaxwellGroup.forced 0 (Relaxation.deficit d.profile.data α) t

def remainder (r : Physical d L hi α K) (t : ℝ) :=
  actual r t - field v d.width d.length - dipoles d α t

theorem remainder_eq (r : Physical d L hi α K) (h : ∀ i, 0 ≤ α i) (p : 0 ≤ t) :
    remainder r t = -MaxwellGroup.forced 0 (gap r) t := by
  have i : IntervalIntegrable (fun s => -r.evolution.J s) volume 0 t :=
    r.evolution.whole.timeInt.neg.intervalIntegrable
  have j : IntervalIntegrable (Relaxation.deficit d.profile.data α) volume 0 t :=
    (interval d.profile.data 0 (h 0) p).add (interval d.profile.data 2 (h 2) p)
  have k := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (j:=fun _ => -entry d) i intervalIntegrable_const
  rw [hold d p,sub_self] at k
  rw [remainder,actual,k,dipoles,← neg_sub,forced_difference (u:=0) (v:=0) j
    (i.sub intervalIntegrable_const),sub_self]
  rfl

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (p : b.Q ≤ L)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

include p in
theorem along (h : Track a y α) (q : 0 < η) :
    ∀ᶠ n in atTop, ∀ {K'} (r : Physical d L hi (α n) K'),
      ‖((1/y n)^2)⁻¹ • remainder r (1/y n) -
        term a (chargeUnit ε) L (driver r₀ a)‖ ≤ η := by
  filter_upwards [propagate r₀ p h q] with n f _ r
  let t := 1/y n
  have pt : 0 < t := one_div_pos.mpr (h.py n)
  let A := a.applyTo (chargeUnit ε) L (driver r₀ a)
  obtain ⟨g,b⟩ := scaled A (slope_cont a _ _ (driver_cont r₀ p a).continuousOn) (h.py n)
  have e := propagated_error pt (gap_integrable r (h.pos n) pt.le) g (f r)
  rw [show t = 1/y n from rfl,b] at e
  have z := mul_le_mul_of_nonneg_left e pt.le
  nth_rw 1 [← Real.norm_of_nonneg pt.le] at z
  rw [← norm_smul,smul_sub,smul_inv_smul₀ pt.ne',smul_smul,← sq] at z
  rw [remainder_eq r (h.pos n) pt.le,term,smul_neg,neg_sub_neg,norm_sub_rev,
    ← inv_smul_smul₀ (pow_ne_zero 2 pt.ne') (∫ s in Ioc (0:ℝ) 1, A s),
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < t^2)]
  exact z.trans_eq (by unfold t; ring)

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
