/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorSquare

/-! # Exact variances under the conditional surviving populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

/-- The survivor probability has density u/m. The conditional
reactivity against the other surviving fuel is its marginal divided
by the common surviving fraction m. -/
def residual (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) (x : X) :=
  (u t x / mass μ u t) * (marginal ν k v t x / mass μ u t - mean μ ν k u v t)^2

def variance (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) := ∫ x, residual μ ν k u v t x ∂μ

include d

theorem variance_formula (h : t ∈ Icc 0 S) :
    Integrable (residual μ ν k u v t) μ ∧
    variance μ ν k u v t =
      second μ ν k u v t / mass μ u t ^ 3 - mean μ ν k u v t ^ 2 := by
  let m := mass μ u t
  let r := activity μ ν k u v t
  let g := marginal ν k v t
  let f := fun x => u t x * g x
  let j := fun x => u t x * g x ^ 2
  have p : 0 < m := mass_pos d h
  have a : Integrable f μ := (survivor_int d h).mul_bdd
    (marginal_data d h).1.aestronglyMeasurable (ae_of_all _ (marginal_data d h).2)
  have b : Integrable j μ := second_int d h
  have e : residual μ ν k u v t = fun x =>
      (1/m^3)*j x - (2*r/m^4)*f x + (r^2/m^5)*u t x := by
    funext x
    change (u t x / m) * (g x / m - r/m^2)^2 = _
    unfold j f
    field_simp
    ring
  have l := (b.const_mul (1/m^3)).sub (a.const_mul (2*r/m^4))
  have k₀ := (survivor_int d h).const_mul (r^2/m^5)
  constructor
  · rw [e]
    exact l.add k₀
  rw [variance,e]
  erw [integral_add l k₀,integral_sub (b.const_mul _) (a.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have y : (∫ x, f x ∂μ) = r := (activity_marginal d h).symm
  rw [y]
  change 1/m^3 * second μ ν k u v t - 2*r/m^4*r + r^2/m^5*m =
    second μ ν k u v t / m^3 - (r/m^2)^2
  field_simp
  ring

theorem residual_nonneg (h : t ∈ Icc 0 S) (x : X) :
    0 ≤ residual μ ν k u v t x :=
  mul_nonneg (div_nonneg ((d.du t h).2 x) (mass_pos d h).le) (sq_nonneg _)

theorem variance_nonneg (h : t ∈ Icc 0 S) : 0 ≤ variance μ ν k u v t :=
  integral_nonneg (residual_nonneg d h)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
