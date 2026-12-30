/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalProfile
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestSharp

/-! # A common five-sample test along a sequence of tritium profiles -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Rates

variable (a : Rates)

def Test (_d₀ : BalancedPulse b W S w Λ L F hi rate) (δ : ℝ)
    (α : Fin 6 → ℝ) (m : ℕ) (η : ℝ) : Prop :=
  5*(m:ℝ)/α 1 ≤ 1 ∧ ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock α),
    ∀ r : Measurement d', Obstruction d' r δ m (α 1) η

theorem Test.smaller {m : ℕ} {η ρ : ℝ} (h : Test d δ α m η) (p : 0 < ρ) (q : ρ ≤ η) :
    Test d δ α m ρ :=
  ⟨h.1,fun d' r => (h.2 d' r).smaller p q⟩

theorem test (d₀ : BalancedPulse b W S w Λ L F hi rate) (q : 0 < δ)
    (R : ℝ) {αₙ : ℕ → Fin 6 → ℝ} (p : ∀ n i, 0 ≤ αₙ n i)
    (l : ∀ n, αₙ n 0 ≤ R) (r : ∀ n, αₙ n 2 ≤ R)
    (t : Tendsto (fun n => αₙ n 1) atTop atTop)
    (k : ∀ s > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock (αₙ n)), Measurement d' →
        ‖normalizedElectric d' (s / αₙ n 1) -
          (a.profile d₀ s + pulseSlope d₀.profile.data (αₙ n) 0)‖ ≤ η) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ ∃ η ∈ Ioo (0:ℝ) 1,
      ∀ᶠ n in atTop, Test d₀ δ (αₙ n) m η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (a.separation d₀ q (Mixed.maxShift d₀ R)),eventually_ge_atTop 1] with m z u
  have v : 1 ≤ (m:ℝ) := by exact_mod_cast u
  obtain ⟨η,e,ρ,j,g⟩ := z
  have k' := Five.eventually (zero_lt_one.trans_le v) fun s i => k s i (ρ s) (j s)
  refine ⟨u,η,e,?_⟩
  filter_upwards [k',t.eventually (eventually_gt_atTop 0),
    t.eventually (eventually_ge_atTop (5*(m:ℝ)))] with n f pos j
  have w := (div_le_one pos).mpr j
  refine ⟨w,?_⟩
  intro d' o
  obtain ⟨b₁,b₂⟩ := g _ (Mixed.slope_bound d₀ (p n) (l n) (r n))
    (fun s => normalizedElectric d' (s / αₙ n 1)) (fun s i => f s i d' o)
  exact obstruction v pos (w.trans (by norm_num)) o b₁ b₂

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
