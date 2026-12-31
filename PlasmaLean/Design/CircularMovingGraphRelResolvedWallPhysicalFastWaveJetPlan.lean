/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetOrbit

/-! # A corrector for arbitrary finite or divergent exposure ratios -/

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

variable (d₀ : Loaded b W S w Λ) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
  (G : ℝ → PhaseHilbert)

structure Plan (T η y : ℝ) (α : Fin 6 → ℝ) (X : ℝ → Species.Phase → ℝ) : Prop where
  profile : Exposure.Profile X
  start : Angular.Bound (X 0) η
  jump : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(G r) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) δ (X r) - lap (X r))) (2*η)
  drift : ∀ {K} (d : Physical d₀ L hi α K), ∀ᶠ n in atTop,
    ∀ s ∈ Icc (0:ℝ) (T/y), ∀ u ∈ Icc (0:ℝ) T,
      Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

variable {L hi}
structure Prepared (X : ℝ → Species.Phase → ℝ) (T η γ t y : ℝ) {α : Fin 6 → ℝ}
    {K : ℝ} (d : Physical d₀ L hi α K) (n : ℕ) : Prop where
  trunc : ∀ u ∈ Icc (0:ℝ) 1, Truncated L ((d.evolution.run n).f u)
  phase : ∀ s ∈ Ioo (0:ℝ) t, ∀ u ∈ Icc (0:ℝ) T,
    Angular.Bound (y⁻¹ • X u) η ∧ Angular.Bound (y⁻¹ • driftAt d n s (X u)) η

  magnetic : ∀ s ∈ Ioo (0:ℝ) t,
    Angular.Bound (driftAt d n s (moving d₀ α (s+γ)) -
      transport d₀ (moving d₀ α (s+γ))) η
  orbit : ∀ s ∈ Ioo (0:ℝ) t, Angular.Bound
    (jump (Mixed.clock α) (d.evolution.ε n) (moving d₀ α (s+γ)) - speedAt d₀ α (s+γ)) η
  jump : ∀ r ∈ Icc (0:ℝ) T,
    Angular.Bound (⇑(G r) - forced X r +
      (y⁻¹ • Angular.jump (Mixed.clock α) (d.evolution.ε n) (X r) - lap (X r))) (2*η)

variable (L hi)
open Rates (scale_small)
variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


theorem Track.plan (h : Track a y α) (j : a.Pair X Y) (pt : 0 ≤ T)
    (b₁ : ∀ u ∈ Icc (0:ℝ) T, Angular.Bound (⇑(G u) - a.rhs X Y u) η)
    (p : 0 < η) :
    ∀ᶠ n in atTop, Plan d₀ L hi G T η (y n) (α n) (a.shifted X Y (y n) (α n)) := by
  obtain ⟨A,_,l⟩ := Rates.bounded j.aux T
  obtain ⟨τ₀,v₀,f₀⟩ := trial_near d₀ L hi j.lead.toProfile T (half_pos p)
  obtain ⟨τ₁,v₁,f₁⟩ := trial_near d₀ L hi j.aux T (half_pos p)
  have m : Tendsto (fun n => T / y n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.high
  filter_upwards [h.jump j b₁ p,scale_small l h.factor_small p,h.high.eventually f₀,
    h.high.eventually f₁,m.eventually (gt_mem_nhds (lt_min v₀.1 v₁.1)),
    h.factor_small.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Fin 6 → ℝ)‖ < 1))]
    with n b e u v g z
  refine ⟨j.shift_profile _ _,?_,b,?_⟩
  · rw [Spectrum.shifted,show X 0 = 0 from funext j.lead.init,zero_add]
    exact e 0 ⟨le_rfl,pt⟩

  intro _ d
  filter_upwards [u (α n) d,v (α n) d] with k y x s b t r
  obtain ⟨w₀,w₁⟩ := le_min_iff.mp (b.2.trans g.le)
  obtain ⟨q₀,d₁⟩ := y s ⟨b.1,w₀⟩ t r
  obtain ⟨q₁,d₂⟩ := x s ⟨b.1,w₁⟩ t r
  refine ⟨Rates.join z.le q₀ q₁,?_⟩
  rw [driftAt,j.advect]
  exact Rates.join z.le d₁ d₂
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
