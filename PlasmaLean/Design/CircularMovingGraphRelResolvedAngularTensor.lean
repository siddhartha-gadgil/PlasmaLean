/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSign

/-! # The exact corrected velocity stress and magnetic response on three occupied species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}



def vv (m : ℝ) (x : Space) (f : Space → ℝ) :=
  ∫ y, f y * ⟪x,V m y⟫ ^ 2

def vh (m : ℝ) (x : Space) (f : Space → ℝ) :=
  ∫ y, f y * (⟪x,V m y⟫ / Collision.H m y)

def isotropic (b : Mixture) (l P : ℝ) (S : Space →ₗ[ℝ] Space) :=
  (P + thirdTrace S) * Z b l - thirdTrace S * Z₂ b l

theorem profile_vv (b : Mixture) (q P : ℝ) (S : Space →ₗ[ℝ] Space) (j x : Space)
    (p : 0 < l) :
    let g := b.profile q l P j S
    vv b.D.mass x g.D + vv b.T.mass x g.T - vv b.E.mass x g.E =
      isotropic b l P S * ‖x‖^2 + Z₂ b l * ⟪S x,x⟫ := by
  dsimp only [vv,Mixture.profile,Mixture.modulate]
  rw [density_VV b.D _ _ _ _ _ p,density_VV b.T _ _ _ _ _ p,density_VV b.E _ _ _ _ _ p,
    Moments.adjusted,deviator,Mixture.number,Moments.count,isotropic,Z,Z₂]
  simp only [mul_inv_rev,div_eq_mul_inv]
  field_simp [p.ne']
  ring

theorem profile_vh (b : Mixture) (P q : ℝ) (S : Space →ₗ[ℝ] Space) (j x : Space)
    (p : 0 < l) :
    let g := b.profile q l P j S
    q^2 * (vh b.D.mass x g.D + vh b.T.mass x g.T + vh b.E.mass x g.E) =
      q * ZB b l * ⟪j,x⟫ := by
  dsimp only [vh,Mixture.profile,Mixture.modulate]
  rw [density_VH b.D _ _ _ _ _ p,density_VH b.T _ _ _ _ _ p,density_VH b.E _ _ _ _ _ p,
    Moments.deuteron,Moments.electron,real_inner_smul_left,real_inner_smul_left,inner_zero_left,ZB]
  by_cases t : q = 0
  · simp [t]
  field_simp
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
