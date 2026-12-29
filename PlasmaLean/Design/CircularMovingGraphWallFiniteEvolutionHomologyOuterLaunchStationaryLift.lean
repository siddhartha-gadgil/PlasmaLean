/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryPath

/-! # Every wall-zero tangential test is an actual infinitesimal slide -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


include u

theorem slide (e : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ) (t : trace Ψ o Z = 0) :
    ∃ R, Sliding (core v.S v.w) W R ∧ Material.velocity R 0 = Z := by
  obtain ⟨φ,g,k,b,h⟩ := Drift.cutoff_exists v.dom.co u.wall.op u.gap
  let Y := φ • Z
  have a : ContDiff ℝ 2 Y := (g.of_le (by norm_num)).smul e
  have f : tsupport Y ⊆ W := (tsupport_smul_subset_left φ Z).trans b
  have j : EqOn Y Z (frontier (core v.S v.w)) := by
    intro x hx
    change φ x • Z x = Z x
    rw [(h _ (frontier_subset_closure hx)).self_of_nhds,one_smul]
  have l : trace Ψ o Y = trace Ψ o (Material.velocity rest.shell 0) := by
    rw [stationary_shell,trace_zero,← t]
    apply trace_agrees u
    rw [Faces.last u]
    exact j
  have w := Rest.solution u zero_lt_one zero_lt_one (by norm_num : (1:ℝ) < 2) univ
  have n : Normal Ψ o rest.shell Y := by
    intro y
    dsimp only
    rw [inner_sub_left,sub_eq_zero]
    exact congrFun l y
  obtain ⟨P,c,d⟩ := full_extension u w.motion.shell w.launch.2.1 a k.smul_right f n
  have m : Sliding (core v.S v.w) W P := by
    refine ⟨c.regular,c.base,c.charts,?_⟩
    filter_upwards [c.face u] with s hs
    simpa [rest,Homeomorph.refl] using hs.symm
  have q : EqOn (Z-Y) 0 Wᶜ := by
    intro x hx
    rw [Pi.sub_apply,r hx,wall_zero f hx,sub_self]
    rfl
  have p : EqOn (Z-Y) 0 (frontier (core v.S v.w)) := by
    intro x hx
    rw [Pi.sub_apply,j hx,sub_self]
    rfl
  obtain ⟨Q,v₀,z⟩ := fixed_clock u (e.sub a) q p
  have i : Sliding (core v.S v.w) W Q := by
    refine ⟨v₀.regular,v₀.base,v₀.charts,Eventually.of_forall fun s => ?_⟩
    simpa [rest,Homeomorph.refl] using (v₀.face s (mem_univ _)).symm
  exact ⟨_,m.join i,by rw [join_velocity m.reg i.reg m.base i.base,d,z]; exact sub_add_cancel Z Y⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
