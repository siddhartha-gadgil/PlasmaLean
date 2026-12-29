/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorPhysical

/-! # Transform and nesting about the specified unit circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

/-- The lift is a polar angle of `(R-1,z)`. Its two winding numbers are
`(1,0)`. The rotation limit uses arbitrary initial phases. -/
def Reading (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  1/3 ≤ |ι| ∧ ∃ Θ, PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ ∧
    ∀ θ φ : ℝ, Tendsto (fun t => (Θ (θ + t * ι) (φ + t) - Θ θ φ) / t) atTop (𝓝 ι)

/-- Two strictly nested analytic tori of the same field, with the unit
circle contained in both bounded regions. The current and rotation bounds
refer to exactly these maps and exactly these winding conventions. -/
def Pair {P : Poly} (s o : InteriorSeed P) (B : Space → Space) (U : Set Space) : Prop :=
  ∃ R z S w, s.RealizedTorus B R z ∧ o.RealizedTorus B S w ∧
    Disjoint (range (torusMap R z)) (range (torusMap S w)) ∧
    range (torusMap R z) ⊆ U ∧ range (torusMap S w) ⊆ U ∧
    closure (core R z) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
    core R z ⊂ core S w ∧ closure (core S w) ⊆ U ∧
    mirrorAxis ⊆ core R z ∧ mirrorAxis ⊆ core S w ∧
    Reading R z s.ι ∧ Reading S w o.ι ∧
    ∀ μ φ ψ : ℝ, 0 < μ →
      EmbeddedCurrentFreeTransform μ B {⟨R,z,s.ι,φ⟩,⟨S,w,o.ι,ψ⟩} 0 (1/3)

/-- Periodic bounded angular errors disappear in the rotation limit. -/
theorem reading {P : Poly} (s : InteriorSeed P) {R z : ℝ → ℝ → ℝ}
    {Θ : ℝ → ℝ → ℝ} (h : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ) :
    Reading R z s.ι := by
  refine ⟨s.tor.2.2.2.2.2.1,Θ,h,?_⟩
  intro θ φ
  have tr : PoloidalAngle (fun a b => R a (φ + b)) (fun a b => z a (φ + b))
      (fun _ => 1) (fun _ => 0) (fun a b => Θ a (φ + b)) := by
    apply PoloidalAngle.ofConst
    · exact h.continuous.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
    · exact fun a b => h.polar a (φ + b)
    · exact fun a b => h.wind_θ a (φ + b)
    · intro a b
      rw [← add_assoc, h.wind_φ]
  simpa only [add_zero] using tr.tendsto s.ι θ

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
