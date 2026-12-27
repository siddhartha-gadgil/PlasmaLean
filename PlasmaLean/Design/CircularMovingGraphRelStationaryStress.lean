/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryVlasov

/-! # Instantaneous source balances for current, momentum and stress -/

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

variable {t : ℝ}

/-- The full equation differentiates one-sidedly at the two pulse endpoints. -/
theorem PrefixEquation.closed {Y R : ℝ → ℝ} (e : PrefixEquation Y R)
    (h : t ∈ Icc (0:ℝ) 10) : HasDerivWithinAt Y (R t) (Icc 0 10) t :=
  ((Burn.Depletion.prefix_deriv e.source h).const_add (Y 0)).congr
    e.equation (e.equation t h)

/-- An identity of observables on the closed pulse also identifies their
instantaneous sources, including the two one-sided endpoint values. -/
theorem rate_eq {F G : ℝ → ℝ} {u v : ℝ}
    (h : t ∈ Icc (0:ℝ) 10)
    (d : HasDerivWithinAt F u (Icc 0 10) t)
    (e : HasDerivWithinAt G v (Icc 0 10) t)
    (eq : ∀ s ∈ Icc (0:ℝ) 10, F s = G s) : u = v := by
  have a := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 10) t h
  exact (d.derivWithin a).symm.trans ((e.congr eq (eq t h)).derivWithin a)

/-- Closed-pulse differentiation of a fixed momentum test. -/
theorem SpeciesEquation.closed {ρ : ℝ → Measure Space} {m : ℝ}
    {R : (Space → ℝ) → ℝ → ℝ} (e : SpeciesEquation ρ m R) (h : t ∈ Icc (0:ℝ) 10)
    {f : Space → ℝ} (c : Continuous f) :
    HasDerivWithinAt (fun s => ∫ p, f p ∂ρ s) (R f t) (Icc 0 10) t :=
  (e.evolution f c).closed h

/-- Continuity of the relativistic velocity for a strictly positive mass. -/
theorem physical_speed_cont {m : ℝ} (hm : 0 < m) :
    Continuous (Profile.speedVector m) :=
  (continuous_const.add (shellK_smooth hm).continuous).inv₀
    (fun x => (add_pos_of_pos_of_nonneg hm (shellK_nonneg m x)).ne') |>.smul continuous_id

namespace SpeciesEquation

variable {ρ : ℝ → Measure Space} {m : ℝ} {R : (Space → ℝ) → ℝ → ℝ}
    (e : SpeciesEquation ρ m R)
include e

/-- Every odd test vanishes on each individual source, irrespective of the
time-varying particle count. -/
theorem odd (h : t ∈ Icc (0:ℝ) 10) {f : Space → ℝ} (cf : Continuous f)
    (odd : ∀ p, f (-p) = -f p) : R f t = 0 := by
  refine rate_eq h (e.closed h cf) (hasDerivWithinAt_const _ _ (0:ℝ)) ?_
  intro s hs
  let r : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have d := ((e.rotation s hs).spherical r).integral_comp
    r.toHomeomorph.measurableEmbedding f
  change (∫ p, f (-p) ∂ρ s) = ∫ p, f p ∂ρ s at d
  simp_rw [odd,integral_neg] at d
  linarith

/-- No net momentum is injected by an individual source. -/
theorem source_momentum (h : t ∈ Icc (0:ℝ) 10) (x : Space) :
    R (fun p => ⟪x,p⟫) t = 0 :=
  e.odd h (by fun_prop) (fun p => by simp)

/-- No source drives a current. This uses the exact relativistic velocity. -/
theorem source_current (h : t ∈ Icc (0:ℝ) 10) (x : Space) :
    R (fun p => ⟪x,Profile.speedVector m p⟫) t = 0 :=
  e.odd h (continuous_const.inner (physical_speed_cont (e.rotation t h).positive))
    (fun p => by simp [Profile.speedVector,shellK])

end SpeciesEquation

/-- One component of the physical tensor, tested with arbitrary directions. -/
def stressTest (m : ℝ) (x y p : Space) :=
  ⟪x,p⟫ * ⟪y,Profile.speedVector m p⟫

/-- The stress observable is an admissible test. -/
theorem stressTest_cont {m : ℝ} (hm : 0 < m) (x y : Space) :
    Continuous (stressTest m x y) :=
  (continuous_const.inner continuous_id).mul
    (continuous_const.inner (physical_speed_cont hm))

/-- The sum of the five charged source stresses vanishes as a tensor.
This uses the physical pressure held by the controller throughout the pulse. -/
theorem Zone.source_stress {a : Preparation} {c N : ℝ} (z : Zone a c N)
    (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :
    z.deuteronSource (stressTest Collision.D x y) t +
    z.tritonSource (stressTest Collision.T x y) t +
    z.slowSource (stressTest Collision.A x y) t +
    z.electronSource (stressTest (restEnergy Bosch.electron) x y) t +
    z.fastSource (stressTest Collision.A x y) t = 0 := by
  have d := stressTest_cont Collision.positive.1 x y
  have tr := stressTest_cont Collision.positive.2.1 x y
  have ash := stressTest_cont Collision.positive.2.2.1 x y
  have el := stressTest_cont (m := restEnergy Bosch.electron)
    (by linarith only [mass_bounds.1]) x y
  have r := ((((z.deuteron_equation.closed h d).add
    (z.triton_equation.closed h tr)).add (z.slow_equation.closed h ash)).add
    (z.electron_equation.closed h el)).add (z.fast_equation.closed h ash)
  refine rate_eq h r (hasDerivWithinAt_const _ _ (32 * ⟪x,y⟫)) ?_
  intro s hs
  simp only [Pi.add_apply,z.electronFlow_eq hs]
  exact (z.physical_moments hs).2.2 x y

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
