/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionIntegrability

/-! # Conservation of the ideal three-region energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

/-- Total kinetic energy, adiabatic energy and magnetic energy, with
the instantaneous minimum taken on the physical vacuum region. -/
def totalEnergy (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) :=
  (plasmaEnergy (core v.R v.z) v.F (m.inner t) (μ*p) γ +
    kinetic (core v.R v.z) m.inner μ ρ t) +
  (plasmaEnergy (core v.S v.w \ core v.R v.z) v.G (m.shell t) (μ*q) γ +
    kinetic (core v.S v.w \ core v.R v.z) m.shell μ σ t) +
  Gap.minimum (W \ core v.S v.w) (H+v.correction.Y) (m.gap t)

include u

theorem energy_rate (h : MotionOn v W m I) (ht : t ∈ I)
    (a : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y)
    (pg : 1 < γ) (ρ σ : ℝ) :
    HasDerivWithinAt (totalEnergy v H W μ p q ρ σ γ m)
      (2 * (∫ y in m.inner t '' core v.R v.z,
          spatialWork v.F m.inner μ p ρ γ t (spatialVelocity m.inner t) y) +
       2 * (∫ y in m.shell t '' (core v.S v.w \ core v.R v.z),
          spatialWork v.G m.shell μ q σ γ t (spatialVelocity m.shell t) y) +
       2 * (∫ y in m.gap t '' (W \ core v.S v.w), first (spatialVelocity m.gap t) Y 0 y))
      I t := by
  have r := inner_side v
  have w := middle_side u
  exact ((rate_spatial r.cp r.md h.inner (h.corePos t ht) r.cont pg μ p ρ).hasDerivWithinAt.add
    (rate_spatial w.cp w.md h.shell (h.shellPos t ht) w.cont pg μ q σ).hasDerivWithinAt).add
    (a.rate_spatial (outer_side u) h.chart h.gap ht)

theorem energy_zero (h : MotionOn v W m I) (ht : t ∈ I) (d : UniqueDiffWithinAt ℝ I t)
    (join : Kinematic v m t) (pg : 1 < γ)
    (eq : Equations v H W μ p q ρ σ γ m t) :
    HasDerivWithinAt (totalEnergy v H W μ p q ρ σ γ m) 0 I t := by
  obtain ⟨Y,a,balance⟩ := eq
  have e := balance _ _ _ (h.admissible ht d join)
  have k := energy_rate u h ht a pg ρ σ
  rw [← mul_add,← mul_add,e,mul_zero] at k
  exact k

/-- Weak momentum with matching normal velocities conserves the
three-region energy along the given path. -/
theorem conserved (h : MotionOn v W m I) (k : Convex ℝ I) (d : UniqueDiffOn ℝ I)
    (pg : 1 < γ) (join : ∀ r ∈ I, Kinematic v m r)
    (eq : ∀ r ∈ I, Equations v H W μ p q ρ σ γ m r) (hs : s ∈ I) (ht : t ∈ I) :
    totalEnergy v H W μ p q ρ σ γ m t = totalEnergy v H W μ p q ρ σ γ m s := by
  have a := fun r hr => energy_zero u h hr (d r hr) (join r hr) pg (eq r hr)
  have b := k.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    a (fun _ _ => (norm_zero (E:=ℝ)).le) hs ht
  simpa [sub_eq_zero] using b

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
