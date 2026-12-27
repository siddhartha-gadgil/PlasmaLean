/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryTimeFuel
public import PlasmaLean.Design.CircularMovingGraphRelStationaryTimeProduct
public import PlasmaLean.Design.CircularMovingGraphRelStationaryTimeThermal

/-! # The six homogeneous kinetic equations on one controlled pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

/-- An admissible angular frequency at each time. No time regularity is
needed since the integrated angular term vanishes at each instant. -/
structure Scattering where
  rate : ℝ → Space → ℝ
  bound : ∀ t ∈ Icc (0:ℝ) 10, AngularRate (rate t)

/-- No angular scattering for the neutral inventory. -/
def Scattering.none : Scattering :=
  ⟨fun _ _ => 0, fun _ _ => AngularRate.zero⟩

/-- An inverse cube frequency with any nonnegative time-dependent prefactor. -/
def Scattering.coulomb (A : ℝ → ℝ) (h : ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ A t) : Scattering :=
  ⟨fun t p => A t / ‖p‖^3,fun t ht => AngularRate.inverse_cube (h t ht)⟩

/-- Homogeneous Vlasov equation in physical momentum with radial angular
scattering and a local source. The weak balance holds for every time-dependent
test on ℝ of class C¹ in time and C² in momentum during the pulse. Both generators
are separately integrable and stationary pointwise in time. -/
structure HomogeneousEquation (ρ : ℝ → Measure Space) (m q : ℝ) (B : ℝ → Space)
    (ν : Scattering) (Q : (Space → ℝ) → ℝ → ℝ) : Prop where
  evolution : SpeciesEquation ρ m Q
  source : Moving Q
  test : ∀ F G : ℝ → Space → ℝ, Continuous (Function.uncurry F) →
    Continuous (Function.uncurry G) →
    (∀ s p, HasDerivAt (fun r => F r p) (G s p) s) →
    (∀ s ∈ Icc (0:ℝ) 10, ContDiff ℝ 2 (F s)) →
    PrefixEquation (fun t => ∫ p, F t p ∂ρ t)
      (fun t => Q (F t) t +
        ∫ p, G t p + rotationTest m q (B t) (ν.rate t) (F t) p ∂ρ t)

/-- Insert a prescribed magnetic field and rate into a source evolution. -/
theorem SpeciesEquation.homogeneous {ρ : ℝ → Measure Space} {m : ℝ}
    {Q : (Space → ℝ) → ℝ → ℝ} (e : SpeciesEquation ρ m Q) (src : Moving Q)
    (q : ℝ) (B : ℝ → Space) (ν : Scattering) :
    HomogeneousEquation ρ m q B ν Q :=
  ⟨e,src,fun _ _ cf cg d c => e.weak_time src q B ν.bound cf cg d c⟩

/-- A single controlled trajectory supplies all six homogeneous equations
with common magnetic field, physical charge ratios, independent collision
frequencies and the very same production and transfer kernels. The factor
q chooses the unit of charge in the magnetic force. -/
theorem Zone.vlasov {a : Preparation} {c N : ℝ} (z : Zone a c N)
    (q : ℝ) (B : ℝ → Space) (d tr fast slow electron : Scattering) :
    HomogeneousEquation z.deuterons Collision.D q B d z.deuteronSource ∧
    HomogeneousEquation z.tritons Collision.T q B tr z.tritonSource ∧
    HomogeneousEquation z.helium Collision.A (2*q) B fast z.fastSource ∧
    HomogeneousEquation z.slow Collision.A (2*q) B slow z.slowSource ∧
    HomogeneousEquation z.electronFlow (restEnergy Bosch.electron) (-q) B electron
      z.electronSource ∧
    HomogeneousEquation z.neutral Collision.N 0 B Scattering.none z.neutralSource :=
  ⟨z.deuteron_equation.homogeneous z.moving_deuteron _ _ _,
    z.triton_equation.homogeneous z.moving_triton _ _ _,
    z.fast_equation.homogeneous z.moving_fast _ _ _,
    z.slow_equation.homogeneous z.moving_slow _ _ _,
    z.electron_equation.homogeneous z.moving_electron _ _ _,
    z.neutron_equation.homogeneous z.moving_neutral _ _ _⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
