/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltJets

/-! # Energy and flux on a meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real

def weight (k : ℕ) (z : ℝ) := (1-z^2)^(k+1)
def gap (k : ℕ) : ℝ := ((k:ℝ)+1)*((k:ℝ)+2)
def density (k : ℕ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  exp (2*t) * (weight (k+1) z * (dz f t z)^2 + gap k * weight k z * (f t z)^2)
def meridianFlux (k : ℕ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  exp (2*t) * 2 * (weight (k+1) z * dz f t z) * (dt f t z + 2 * f t z)
def square (k : ℕ) (g : ℝ → ℝ → ℝ) (t z : ℝ) :=
  exp (2*t) * weight k z * (g t z)^2

theorem gap_ge (k : ℕ) : 2 ≤ gap k := by
  unfold gap
  nlinarith [(show (0:ℝ) ≤ k by positivity)]

theorem weight_pos (k : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : 0 ≤ weight k z :=
  pow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1,hz.2])) _

theorem weight_le (k : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : weight k z ≤ 1 :=
  pow_le_one₀ (by nlinarith [hz.1,hz.2] : 0 ≤ 1-z^2) (by nlinarith)

theorem weight_mono (k : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    weight (k+1) z ≤ weight k z := by
  have p := weight_pos k hz
  unfold weight at *
  rw [pow_succ]
  exact mul_le_of_le_one_right p (by nlinarith)

theorem weight_cont (k : ℕ) : Continuous (weight k) := by unfold weight; fun_prop

variable {f : ℝ → ℝ → ℝ}

/-- Divergence form for one differentiated meridian generator. -/
theorem Poly.weighted_z (a : Poly f) (k : ℕ) (t z : ℝ) :
    HasDerivAt (fun x => weight (k+1) x * dz f t x)
      (weight k z * (meridian k (f t) z + gap k * f t z)) z := by
  have d := (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)).pow (k+1+1)).mul
    (a.z.spaceDeriv t z)
  convert d using 1
  · rfl
  simp only [meridian,dz,gap,weight,Pi.pow_apply,Pi.sub_apply,Nat.succ_sub_one]
  unfold dz
  push_cast
  ring

def densityRate (k : ℕ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  exp (2*t)*2 * (weight (k+1) z * (dz f t z)^2 + gap k * weight k z * (f t z)^2) +
  exp (2*t) * (weight (k+1) z * (2 * dz f t z * dz (dt f) t z) +
    gap k * weight k z * (2 * f t z * dt f t z))

def fluxRate (k : ℕ) (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  exp (2*t)*2 * (weight k z * (meridian k (f t) z + gap k * f t z)) *
    (dt f t z + 2*f t z) +
  exp (2*t)*2 * (weight (k+1) z * dz f t z) * (dz (dt f) t z + 2*dz f t z)

theorem Poly.density_deriv (a : Poly f) (k : ℕ) (t z : ℝ) :
    HasDerivAt (fun s => density k f s z) (densityRate k f t z) t := by
  have d := ((hasDerivAt_id' t).const_mul 2).exp.mul
    ((((a.z.timeDeriv t z).pow 2).const_mul (weight (k+1) z)).add
      (((a.timeDeriv t z).pow 2).const_mul (gap k * weight k z)))
  rw [a.commute] at d
  convert d using 1
  · rfl
  norm_num [densityRate]

theorem Poly.flux_deriv (a : Poly f) (k : ℕ) (t z : ℝ) :
    HasDerivAt (meridianFlux k f t) (fluxRate k f t z) z := by
  have d := ((a.weighted_z k t z).const_mul (exp (2*t)*2)).mul
    ((a.t.spaceDeriv t z).add ((a.spaceDeriv t z).const_mul 2))
  exact d

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
