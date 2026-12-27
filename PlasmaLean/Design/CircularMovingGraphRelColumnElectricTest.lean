/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSolution

/-! # Convergence of observed fields for a realized planar column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Average (Spacetime)
open Kernel.Local.Reaction Planar
namespace Realization
variable {T e M P D Z L A : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem lifted_fields (ha : A < T) :
    ∀ᵐ x ∂tube A r.b, Tendsto (fun n =>
      ((E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))).val x.1 x.2,
       (B (r.k ((r.z ∘ r.φ) n)) r.pt.le noField (r.u ((r.z ∘ r.φ) n))).val x.1 x.2))
      atTop (𝓝 (Line.electric H (Kinetic.current e L (linePhase r.b r.g)) (x.1,x.2 2),
        Line.magnetic H (Kinetic.current e L (linePhase r.b r.g)) (x.1,x.2 2))) := by
  have lim : Tendsto r.t atTop (𝓝 T) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨b,p,q⟩ := exists_between ha
      exact (r.sample.reach b q).mono fun _ j => p.trans_le j
    exact fun a h => .of_forall fun n => (r.stop n).le.trans_lt h
  obtain ⟨_,_,step⟩ := r.step
  exact Column.lifted_fields (ρ := fun n => par.loss + Transfer.Sensors.shift par + (r.δ n)⁻¹)
    (G := fun n => r.src.gain r.measurable (r.δ n)) (x₀ := fun _ => r.x₀)
    (k := r.k) (u := r.u) (f := r.f) r.run r.unit r.small r.tangent step r.wide r.shrink
    (r.sample.mono.comp r.mono) (fun n => (r.stop n).le) lim r.conv r.solution.identify
    (by linarith [r.pz,r.space,r.span,r.pt]) (by linarith [r.pz,r.space,r.span,r.pt]) ha

theorem field_bound :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (r.R+T),
      ‖(E (r.k ((r.z ∘ r.φ) n)) r.pt.le (r.u ((r.z ∘ r.φ) n))).val t x‖ ≤
        ceiling (charges e) M r.N D L T ∧
      ‖(B (r.k ((r.z ∘ r.φ) n)) r.pt.le noField (r.u ((r.z ∘ r.φ) n))).val t x‖ ≤
        ceiling (charges e) M r.N D L T := by
  filter_upwards [r.full] with n hn t ht x hx
  exact (r.run _).bound (r.unit _) (r.small _) r.tangent r.wide r.bd r.start
    (by linarith [r.pz,r.space,r.span,r.pt]) (r.pd _) (r.stop _) (hn.1.symm ▸ ht) hx

end Realization
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
