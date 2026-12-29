/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativeCells

/-! # A relative integration by parts on the vacuum gap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

variable {R S : ℝ → ℝ → ℝ}

/-- The test is supported away from the fixed outer wall and vanishes
on the inner torus. No normal boundary condition on B is needed. -/
theorem gradient (s : Side (W \ core R S) B)
    (emb : EmbeddedTorus R S) (op : IsOpen (core R S)) (cp : IsCompact (closure (core R S)))
    (cw : IsCompact (closure W)) (sub : core R S ⊆ W)
    {f : Space → ℝ} (c : ContDiff ℝ 1 f) (h : tsupport f ⊆ W)
    (zero : ∀ q, f (torusMap R S q) = 0) :
    (∫ x in W \ core R S, fderiv ℝ f x (B x)) = 0 := by
  obtain ⟨Ω,t,l,cb⟩ := s.ext
  obtain ⟨F,a,k,e⟩ := cut_regular s.cp t l (by norm_num) cb
  have eq : EqOn (fun x => fderiv ℝ f x (B x)) (fieldDiv (f • F)) (W \ core R S) := by
    intro x hx
    have i := e x (subset_closure hx)
    have d : fieldDiv F x = 0 := by
      rw [fieldDiv,i.fderiv_eq]
      exact s.div x hx
    change _ = fieldDiv (fun y => f y • F y) x
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (a.differentiable one_ne_zero x),
      QSRank.along,i.self_of_nhds,d,mul_zero,add_zero]
  have u : ∀ x ∉ W, fieldDiv (f • F) x = 0 := by
    intro x hx
    have z : x ∉ tsupport (f • F) :=
      fun q => hx (h (tsupport_smul_subset_left f F q))
    rw [fieldDiv,fderiv_of_notMem_tsupport ℝ z]
    simp [divOp]
  have tan : TangentTrace R S (f • F) := fun q => ⟨0,by simp [zero]⟩
  have g : IntegrableOn (fieldDiv (f • F)) W :=
    ((QSRank.continuous_fieldDiv (c.smul a)).continuousOn.integrableOn_compact
      cw).mono_set subset_closure
  rw [setIntegral_congr_fun s.md eq,setIntegral_sdiff op.measurableSet g sub,
    Stress.core_div emb op cp (c.smul a) k.smul_left tan,
    setIntegral_eq_integral_of_forall_compl_eq_zero u,integral_fieldDiv_eq_zero
      (c.smul a) k.smul_left,sub_zero]

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
