/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditSurjective

/-! # Uniform vacuum response estimate for finite Fourier lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Response

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

theorem energy_eq (x : ShellL2 D) : Load.energy D x = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Load.energy,real_inner_self_eq_norm_sq]

include u in
theorem finite :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : Surface, Half o g → ∀ S : Finset FaceMode,
      ∃ T : ShellL2 (Exterior v W), WallResponse v H W (WallL2.truncate o g S) T ∧
        ‖T‖^2 ≤ L * o.loadHalf g := by
  obtain ⟨_,co,sep⟩ := face_separation u
  obtain ⟨A,pA,a⟩ := truncated_lift u.reg o i u.wall.op co sep.symm
  obtain ⟨M,pM,m⟩ := costs (WallPath.outer_side u)
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  refine ⟨M*A,by positivity,?_⟩
  intro g hg S
  obtain ⟨Z,c,z,r,_,e⟩ := a g hg S
  have k : HasCompactSupport Z :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (z.trans subset_closure)
  have w : WallMotion i o Ψ W (component Ψ i Z) (component Ψ o Z) Z Z Z :=
    ⟨c,c,c,z,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let T := responseMap u (common i o Ψ c)
  have h : WallResponse v H W (component Ψ o Z) T := least u (common i o Ψ c)
  refine ⟨T,r ▸ h,?_⟩
  rw [← energy_eq,mul_assoc]
  refine (h.2 (frozen Z (H+v.correction.Y)) ⟨wall_launch_mem v u.wall.cp
    u.wall.inside vac sub c,fun _ ca => vacuum_work v u.ref u.axis u.reg u.last
      u.outer u.wall.op u.wall.cp u.wall.inside u.gap vac sub ej w ca⟩).trans ?_
  exact (m Z c k).1.trans (mul_le_mul_of_nonneg_left e pM)

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
