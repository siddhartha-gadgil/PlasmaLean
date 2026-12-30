/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCore
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressBulk

/-! # The exterior weak pairing with fixed wall flux -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}

include u

theorem outer_trace (z : Plane) :
    (H + v.correction.Y) (Forms.torusMap v.S v.w z) = l • F z := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
  have eq := v.trace₄ z
  rw [ev] at eq
  exact eq

theorem outer_mem (z : Plane) :
    Forms.torusMap v.S v.w z ∈ W \ core v.S v.w := by
  rw [← u.last,← u.outer]
  have hi : movedPoint Ψ o z ∈ closure (Ψ '' core o.R o.z) := by
    rw [← Ψ.image_closure]
    apply mem_image_of_mem
    rw [o.closure_core_eq u.ref.oo]
    exact Or.inr (mem_range_self z)
  have g := u.gap
  rw [← u.outer] at g
  refine ⟨g hi,?_⟩
  rintro ⟨x,hx,eq⟩
  have e : x = o.toTestFace.map z := Ψ.injective eq
  exact disjoint_left.mp o.core_off hx ⟨z,e.symm⟩

theorem vacuum_local : Local (W \ core v.S v.w) W (H + v.correction.Y) := by
  intro φ c a
  have s := outer_side u
  obtain ⟨Ω,o,r,d⟩ := s.ext
  obtain ⟨Z,b,_,e⟩ := cut_regular s.cp o r (by norm_num) d
  have sub : tsupport (φ • Z) ⊆ W := (tsupport_smul_subset_left φ Z).trans a
  have tan : TangentTrace v.S v.w (φ • Z) := by
    intro z
    obtain ⟨k,hk⟩ := v.tangent₄ z
    refine ⟨φ (Forms.torusMap v.S v.w z) • k,?_⟩
    change _ = φ _ • Z _
    rw [map_smul,hk,(e _ (subset_closure (outer_mem u z))).self_of_nhds,outer_trace u z]
  have k : HasCompactSupport (φ • Z) :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (sub.trans subset_closure)
  have j : IntegrableOn (fieldDiv (φ • Z)) W :=
    (((QSRank.continuous_fieldDiv (c.smul b)).continuousOn).integrableOn_compact
      u.wall.cp).mono_set subset_closure
  apply Eq.trans (b := ∫ x in W \ core v.S v.w, fieldDiv (φ • Z) x)
  · apply setIntegral_congr_fun s.md
    intro x hx
    have ed := e x (subset_closure hx)
    have n : fieldDiv Z x = 0 := by rw [fieldDiv,ed.fderiv_eq]; exact s.div x hx
    change _ = fieldDiv (fun y => φ y • Z y) x
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (b.differentiable one_ne_zero x),
      QSRank.along,n,mul_zero,add_zero,ed.self_of_nhds]
  rw [setIntegral_sdiff v.dom.oo.measurableSet j (subset_closure.trans u.gap),
    WallLinear.Stress.compact_div u.wall.cp (c.smul b) sub,
    Stress.core_div v.dom.outer v.dom.oo v.dom.co (c.smul b) k tan,sub_zero]

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
