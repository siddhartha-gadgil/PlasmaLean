/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidSmall

/-! # Analyticity of the equation throughout each selected turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {p : Poly}

def LaunchDomain (F : Flow p (2*π)) : Set Plane :=
  interior {z | F.u z 0 = z ∧ ∀ t ∈ Icc (-(2*π)) (2*π),
    HasDerivAt (F.u z) (speed p t (F.u z t)) t ∧
    AnalyticAt ℝ (Function.uncurry (speed p)) (t,F.u z t)}

theorem launch_domain (F : Flow p (2*π)) : F.LaunchDomain ∈ 𝓝 0 := by
  apply isOpen_interior.mem_nhds
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [F.solution] with z hz
  refine ⟨hz.1,?_⟩
  intro t ht
  obtain ⟨der,rad,ang⟩ := hz.2 t ht
  exact ⟨der,speed_analytic rad (lt_trans (by norm_num) ang)⟩

def FlowAnalytic (F : Flow p (2*π)) :=
  ∀ z ∈ F.LaunchDomain, ∀ t ∈ Ioo (-(2*π)) (2*π),
    AnalyticAt ℝ (fun y : ℝ × Plane => F.u y.2 y.1) (t,z)

theorem SectionWitness.upgrade {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (d : SectionWitness F R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (flow : F.FlowAnalytic) (curve : d.Competitor) :
    AnalyticOnNhd ℝ (torusMap R z) univ :=
  d.analytic curve (fun x => flow _ (inside x))

end PlasmaLean.Circular.Construction.Flow
