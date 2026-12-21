/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEnergyClock

/-! # The full energy-direction equation in phase coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

local notation "Chart" => ℝ × ℝ × Plane

/-- Parallel one-form in phase, energy and label coordinates. -/
def parallel (x : Chart) : Chart →L[ℝ] ℝ :=
  D.density x • ContinuousLinearMap.fst ℝ ℝ (ℝ × Plane) +
  D.energyCoeff x • ((ContinuousLinearMap.fst ℝ ℝ Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))) +
  (D.form x).comp ((ContinuousLinearMap.snd ℝ ℝ Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane)))

theorem parallel_apply (x v : Chart) :
    D.parallel x v = D.density x * v.1 + D.energyCoeff x * v.2.1 + D.form x v.2.2 := rfl

/-- Phase-normalized tangent in the full chart. -/
def direction (ε : ℝ) (x : Chart) : Chart := (1,0,D.drift ε x)

/-- The coefficient derivative has one term per coordinate block. -/
theorem parallel_diff (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ v w : Chart,
      fderiv ℝ D.parallel x v w = fderiv ℝ D.density x v * w.1 +
        fderiv ℝ D.energyCoeff x v * w.2.1 + fderiv ℝ D.form x v w.2.2 := by
  have cp : ContDiffAt ℝ 1 D.parallel (u,2-cos θ,0) := by
    have A : ContDiffAt ℝ 1 D.density (u,2-cos θ,0) := by simpa using D.density_smooth u 1
    have R : ContDiffAt ℝ 1 D.energyCoeff (u,2-cos θ,0) := by simpa using D.energyCoeff_smooth u 1
    have Q : ContDiffAt ℝ 1 D.form (u,2-cos θ,0) := by simpa using D.form_smooth hh hp u 1
    exact ((A.smul contDiffAt_const).add (R.smul contDiffAt_const)).add
      (Q.clm_comp contDiffAt_const)
  filter_upwards [cp.eventually (by simp),(D.density_smooth u 1).eventually (by simp),
    (D.energyCoeff_smooth u 1).eventually (by simp),(D.form_smooth hh hp u 1).eventually
      (by simp)] with x h a r q v w
  have d := (h.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have e := ((((a.differentiableAt (by simp)).hasFDerivAt.mul (hasFDerivAt_const w.1 x)).add
    ((r.differentiableAt (by simp)).hasFDerivAt.mul (hasFDerivAt_const w.2.1 x))).add
    ((q.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w.2.2 x)))
  have eq := d.unique e
  simpa [ContinuousLinearMap.flip_apply,mul_comm] using
    congrArg (fun L : Chart →L[ℝ] ℝ => L v) eq

/-- Energy tests recover the clock. Fixed-energy tests are precisely the
characteristic equation already established for the reduced return. -/
theorem extended_equation (hh : IsHarmonic p) (hp : Seed.Fits p) (u : ℝ) :
    ∀ᶠ x in 𝓝 (u,2-cos θ,(0:Plane)), ∀ ε : ℝ, D.Shell ε x → ∀ w : Chart,
      labelFlux p x.2.2 * ((D.drift ε x).1*w.2.2.2 - (D.drift ε x).2*w.2.2.1) +
      ε * (fderiv ℝ D.parallel x (D.direction ε x) w -
        fderiv ℝ D.parallel x w (D.direction ε x)) = -ε * D.clock ε x * w.2.1 := by
  filter_upwards [D.parallel_diff hh hp u] with x dx ε sh w
  have k := sh.2.2.2 (w.1,w.2.2)
  change phaseSkew D.density D.form (labelFlux p) ε x (1,D.drift ε x) (w.1,w.2.2) = 0 at k
  have eq : w = (w.1,0,w.2.2) + w.2.1 • ((0,1,0) : Chart) := by ext <;> simp
  have a := congrArg (fderiv ℝ D.density x) eq
  have q := congrArg (fderiv ℝ D.form x) eq
  rw [map_add,map_smul] at a q
  rw [dx,dx,a,q]
  simp only [direction,clock,phaseSkew,add_apply,smul_apply,smul_eq_mul,mul_zero] at k ⊢
  linear_combination k

end PlasmaLean.Circular.Construction.Flow.PhaseData
