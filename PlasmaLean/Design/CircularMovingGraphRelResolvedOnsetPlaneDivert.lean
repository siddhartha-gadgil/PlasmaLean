/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneExclude

/-! # Testing a different component of a solenoidal current tangent to the plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}

variable {P Q j : Space → Space} {D a : ℝ} {h g : ℝ → ℝ}


theorem recover (k : Continuous κ) (cj : ContDiff ℝ 1 j)
    (zj : ∀ z, κ z = 0 → j z = 0)
    (t : ∀ᵐ z ∂volume, κ z ∈ Ioc 0 η → ⟪e,j z⟫ = 0)
    (p : 0 ≤ κ x) (q : κ x < η) : ⟪e,j x⟫ = 0 := by
  rcases p.eq_or_lt with l|l
  · rw [zj x l.symm,inner_zero_right]
  by_contra w
  have c : Continuous (fun y => ⟪e,j y⟫) := continuous_const.inner cj.continuous
  have b : IsOpen ((κ ⁻¹' Ioo 0 η) ∩ {y | ⟪e,j y⟫ ≠ 0}) := (isOpen_Ioo.preimage k).inter
    (isOpen_ne_fun c (continuous_const (y:=(0:ℝ))))
  have m := b.measure_pos volume (show ((κ ⁻¹' Ioo 0 η) ∩ {y | ⟪e,j y⟫ ≠ 0}).Nonempty
    from ⟨x,⟨l,q⟩,w⟩)
  refine m.ne' (measure_mono_null ?_ (ae_iff.mp t))
  intro y h f
  exact h.2 (f ⟨h.1.1,h.1.2.le⟩)

theorem diverted {F : Space} (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) (ka : HasCompactSupport A)
    (p : ∀ x, 0 ≤ level e D x → 0 ≤ ⟪A x,e⟫)
    (q : ∀ᵐ x ∂volume, 0 ≤ level e D x → 0 ≤ fieldDiv A x + ⟪F,j x⟫)
    (k : Continuous κ) (m : ∃ x, 0 < level e D x ∧ 0 < κ x)
    (g : ∀ x, 0 < level e D x → 0 < κ x → 0 < ⟪A x,e⟫)
    (z : ∀ x, 0 ≤ level e D x → ⟪e,j x⟫ = 0) : False := by
  let B := fun x => level F 0 x • j x
  have c : ContDiff ℝ 1 B := (level_smooth F 0).smul cj
  have r : HasCompactSupport B := kj.smul_left (f:=level F 0)
  have u (x : Space) (l : 0 ≤ level e D x) : ⟪A x + B x,e⟫ = ⟪A x,e⟫ := by
    rw [inner_add_left,real_inner_comm e (B x)]
    simp [B,real_inner_smul_right,z x l]
  refine obstruct (A:=fun x => A x + B x) (e:=e) (D:=D) cj kj dj
    (fun x l => (s x l).add c.contDiffAt) (ka.add r)
    (fun x l => (p x l).trans_eq (u x l).symm) ?_ k m
    (fun x l a => (g x l a).trans_eq (u x l.le).symm)
  filter_upwards [q] with x h
  intro l
  have a : fieldDiv B x = ⟪F,j x⟫ := by
    unfold B
    rw [fieldDiv_smul (level_deriv F 0 x).differentiableAt
      (cj.differentiable one_ne_zero x),dj,mul_zero,add_zero,QSRank.along,(level_deriv F 0 x).fderiv]
    rfl
  rw [div_sum ((s x l).differentiableAt one_ne_zero) (c.differentiable one_ne_zero x),
    a,z x l,add_zero]
  exact h l

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
