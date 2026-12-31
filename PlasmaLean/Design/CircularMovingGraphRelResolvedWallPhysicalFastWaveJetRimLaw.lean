/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimRelative

/-! # A simultaneous two-parameter relative law for SI electric energies -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


/-- Relative accuracy for the full time-dependent prediction. If H is
constant this is Tritium.Fits. -/
def Tracks (Y H : ℝ → ℝ) (η T : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) T, |Y t - H t * t^4| ≤ η * (H t * t^4)

theorem tracks_const (Y : ℝ → ℝ) (H η T : ℝ) :
    Tracks Y (fun _ => H) η T ↔ Tritium.Fits Y H η T := Iff.rfl

theorem tracking_threshold (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ u > (0:ℝ), ∀ a b y H t : ℝ, 0 ≤ a → 0 ≤ b → 0 < t →
      y/t^4 = pressureUnit*SI.light^3/8*a^2 →
      H = pressureUnit*SI.light^3*b^2/8 → |a-b| ≤ u*b →
        |y-H*t^4| ≤ η*(H*t^4) := by
  have k : 0 < pressureUnit*SI.light^3/8 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  obtain ⟨u,p,g⟩ := relative_transfer k j.1 j.2
  refine ⟨u,p,?_⟩
  intro a b y H t h i l x u₁ w
  rcases i.eq_or_lt with i|i
  · subst b
    simp only [sub_zero,mul_zero,abs_nonpos_iff] at w
    subst a
    rw [div_eq_iff (pow_pos l 4).ne'] at x
    simp [u₁,x]
  exact g b i a b y H t h i.le l x u₁ (by rw [u₁]; exact le_of_eq (by ring)) w

/-- A single relative-accuracy interval for all six nonnegative rates,
all polarizations and every window containing a fixed rim. The interval
depends only on rates zero and two. Channels one and four affect the
coefficient via their exposure, with no smallness restriction on either. -/
theorem wavePair_law (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K),
      let T := c/(1+α 0+α 2)
      Tracks (totalJoules r) (fun t => totalPrice (wavePair r t)) η T ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 →
      Tracks (polarized r B e) (fun t => Sensor.price B e (wavePair r t)) η T := by
  obtain ⟨u,g,y⟩ := tracking_threshold j
  obtain ⟨c,i,f⟩ := wavePair_relative r₀ p q g
  refine ⟨c,i,?_⟩
  intro α z K r T
  constructor
  · intro t h
    obtain ⟨v,_,w,_⟩ := f α z r t h
    exact y ‖signature r t‖ ‖wavePair r t‖ _ _ t (norm_nonneg _) (norm_nonneg _) h.1
      (by rw [(normalized_energy _ 0 r MeasurableSet.univ v).2,totalPrice]; ring)
      rfl ((abs_norm_sub_norm_le ..).trans w)
  intro B b₁ b₂ e n t h
  obtain ⟨v,_,_,w⟩ := f α z r t h
  exact y ‖Sensor.probe B e (signature r t)‖ ‖Sensor.probe B e (wavePair r t)‖ _ _ t
    (norm_nonneg _) (norm_nonneg _) h.1
    (by rw [(normalized_energy B e r b₁ v).1,Sensor.price]; ring)
    rfl ((abs_norm_sub_norm_le ..).trans (w B b₁ b₂ e n))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
