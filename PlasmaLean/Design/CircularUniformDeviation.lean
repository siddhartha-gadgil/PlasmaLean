/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformImmersion
public import PlasmaLean.Design.CircularWindingCollar

/-! # Local continuation of normalized differences of winding traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy
open Metric
variable {ι : Type*} {K : Map3} {B : Space → Space} {ω : ℝ} {t x r b : ι → ℝ}

def deviation (K : Map3) (B : Space → Space) (X : ι → Map3) (s : ι → ℝ) (i : ι) : Map3 :=
  (s i)⁻¹ • (X i - B ∘ K)

theorem uniform_deviation (seed : ImmersedSeed K (B ∘ K) ω)
    (base : AnalyticOnNhd ℝ (B ∘ K) univ)
    (a : ∀ i, WindingTrace K (B ∘ K) (t i) (x i) (r i) (b i))
    (s : ι → ℝ) (y : Plane) (hd : UniformData (deviation K B (fun i => (a i).X) s) y) :
    UniformExtends K (deviation K B (fun i => (a i).X) s) y := by
  apply uniform_immersed (seed.ak y trivial) hd
    (F := fun i => (s i)⁻¹ • ((a i).F - seed.F)) _ (seed.imm y)
  unfold CompatibleFamily
  filter_upwards with z i
  have f := (a i).af z trivial
  have g := seed.af z trivial
  refine ⟨analyticAt_const.smul (f.sub g),
    analyticAt_const.smul (((a i).ax z trivial).sub (base z trivial)),?_⟩
  intro v
  rw [fderiv_const_smul (f.sub g).differentiableAt,
    fderiv_sub f.differentiableAt g.differentiableAt]
  simp only [deviation,Pi.smul_apply,Pi.sub_apply,real_inner_smul_left,inner_sub_left,
    (a i).dual,seed.pot,smul_apply,sub_apply,smul_eq_mul]

end Cauchy

end PlasmaLean.Circular.Construction.Flow
