/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterFaces

/-! # Relative integration by parts with a fixed conducting wall -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


include u

theorem tangent_gap : TangentTrace v.S v.w (H+v.correction.Y) := by
  obtain ⟨_,_,⟨Ω,vac,sub,ej⟩,_,_⟩ := u.pressure
  intro z
  have f (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  have g := v.trace₄ z
  rw [f] at g
  rw [Pi.add_apply,g]
  exact v.tangent₄ z

/-- The primitive may be nonzero on the moving interface. It must
vanish on the wall, where the static field may carry normal flux. -/
theorem integration {f : Space → ℝ} (c : ContDiff ℝ 1 f) (h : EqOn f 0 Wᶜ) :
    (∫ x in W \ core v.S v.w, fderiv ℝ f x ((H+v.correction.Y) x)) = 0 := by
  have s := outer_side u
  obtain ⟨Ω,t,l,cb⟩ := s.ext
  obtain ⟨L,a,k,e⟩ := cut_regular s.cp t l (by norm_num) cb
  have eq : EqOn (fun x => fderiv ℝ f x ((H+v.correction.Y) x)) (fieldDiv (f • L))
      (W \ core v.S v.w) := by
    intro x hx
    have i := e x (subset_closure hx)
    have d : fieldDiv L x = 0 := by
      rw [fieldDiv,i.fderiv_eq]
      exact s.div x hx
    change _ = fieldDiv (fun y => f y • L y) x
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (a.differentiable one_ne_zero x),
      QSRank.along,i.self_of_nhds,d,mul_zero,add_zero]
  have tan : TangentTrace v.S v.w (f • L) := by
    intro z
    obtain ⟨w,q⟩ := tangent_gap u z
    have i : Forms.torusMap v.S v.w z ∈ W \ core v.S v.w :=
      ⟨u.gap (frontier_subset_closure ((Faces.last u).subset (mem_range_self z))),
        fun b => pathComponentIn_subset b (mem_range_self z)⟩
    exact ⟨f _ • w,by rw [Pi.smul_apply',map_smul,q,(e _ (subset_closure i)).self_of_nhds]⟩
  have z : EqOn (f • L) 0 Wᶜ := by
    intro x hx
    simp [h hx]
  rw [setIntegral_congr_fun s.md eq,setIntegral_sdiff v.dom.oo.measurableSet
    (Rest.div_int u.wall.cp (c.smul a)) (subset_closure.trans u.gap),
    Stress.core_div v.dom.outer v.dom.oo v.dom.co (c.smul a) k.smul_left tan,
    Rest.zero_div u.wall.cp u.wall.op.measurableSet (c.smul a) k.smul_left z,sub_zero]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
