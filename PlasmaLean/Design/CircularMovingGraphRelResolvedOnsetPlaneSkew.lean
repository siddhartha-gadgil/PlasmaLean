/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneDivert

/-! # The cap obstruction with a transverse current component -/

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


open Plane

/-- When the current has zero component in the direction of the
plane, no other constant projection can balance the weighted stresses. -/
theorem exclude_skew (w : ℝ) (p : 0 < w) (O : Set Space)
    (o : IsOpen O) (n : O.Nonempty) (b : Bornology.IsBounded O)
    (e F : Space) (u : ‖e‖ = 1)
    {h g : ℝ → ℝ} {η : ℝ} (v : Weights h g η)
    {P Q j : Space → Space} (cp : ContDiff ℝ 1 P) (cq : ContDiff ℝ 1 Q)
    (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (zj : ∀ z, fraction w O z = 0 → j z = 0)
    {a C δ : ℝ} (pa : 0 < a) (c : 0 < C) (d : 0 < δ)
    (bd : ∀ z, fraction w O z ≤ δ →
      ‖P z‖ ≤ C * fraction w O z ∧ ‖Q z‖ ≤ C * fraction w O z ∧
      a * fraction w O z * h (fraction w O z) ≤
        ⟪h (fraction w O z) • Q z - g (fraction w O z) • P z,e⟫)
    (eq : ∀ᵐ z ∂volume, fraction w O z ∈ Ioc 0 η →
      ⟪e,j z⟫ = 0 ∧
      g (fraction w O z) * fieldDiv P z - h (fraction w O z) * fieldDiv Q z = ⟪F,j z⟫) :
    False := by
  let κ := fraction w O
  obtain ⟨k,r,m⟩ := Plane.gas p o b
  obtain ⟨D,i,s⟩ := Plane.cap p o n b u v C (half_pos pa) d
  have j₁ (z : Space) (l : κ z ≤ δ) : ‖P z‖ ≤ C * κ z ∧ ‖Q z‖ ≤ C * κ z :=
    ⟨(bd z l).1,(bd z l).2.1⟩
  let Y := Plane.row (a/2) κ e P Q h g
  have sign (z : Space) (l : 0 ≤ level e D z) (q : 0 < κ z) : 0 < ⟪Y z,e⟫ := by
    have u₀ : 0 < h (κ z) := v.hpos _ ⟨q,(s z l).1.le⟩
    refine (mul_pos (mul_pos (half_pos pa) q) u₀).trans_le (Plane.row_sign u ?_)
    rw [show 2 * (a/2) = a by ring]
    exact (bd z (s z l).2.1.le).2.2
  refine Plane.diverted (F:=F) (e:=e) (D:=D) (A:=Y) cj kj dj
    (fun z l => Plane.row_smooth k r u cp cq v (half_pos pa) c
      (s z l).1 (s z l).2.1 j₁)
    (Plane.row_compact m (fun z t => j₁ z (t.trans_le d.le))) ?_ ?_
    k.continuous i (fun z l => sign z l.le)
    (fun z l => Plane.recover k.continuous cj zj (eq.mono fun _ t p => (t p).1) (r z)
      (s z l).1)
  · intro z l
    rcases (r z).eq_or_lt with t|t
    · obtain ⟨j₁,j₂⟩ := j₁ z (s z l).2.1.le
      have y : Y z = 0 := Plane.row_zero t.symm j₁ j₂
      rw [y,inner_zero_left]
    exact (sign z l t).le
  filter_upwards [eq] with z hz
  intro l
  obtain ⟨f,i,t,g₁⟩ := s z l
  rcases (r z).eq_or_lt with y|y
  · unfold Y
    rw [Plane.div_zero k r u v (half_pos pa) y.symm i j₁,zj z y.symm,inner_zero_right,add_zero]
  have j₂ : κ z ∈ Ioc 0 η := ⟨y,f.le⟩
  obtain ⟨v₁,v₂⟩ := j₁ z i.le
  unfold Y
  have y₀ : ⟪e,⟪F,j z⟫ • e⟫ = ⟪F,j z⟫ := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,u]
    ring
  rw [← y₀,Plane.div_positive (j:=fun z => ⟪F,j z⟫ • e) k cp cq v j₂
    ((hz j₂).2.trans y₀.symm)]
  exact Plane.absorb _ y (v.hpos _ j₂) (half_pos pa)
    (Plane.adjust_bound u (half_pos pa) y.le v₂) v₁ (t y) g₁

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
