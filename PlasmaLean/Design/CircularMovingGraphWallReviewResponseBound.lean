/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewResponsePair

/-! # From finite truncations to the least vacuum field for every half-order height -/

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

include u in
theorem bounded :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : Surface, Half o g →
      ∃ T : ShellL2 (Exterior v W), WallResponse v H W g T ∧
        ‖T‖ ≤ L * √(o.loadHalf g) := by
  obtain ⟨M,pM,m⟩ := finite u
  refine ⟨√M,sqrt_nonneg _,?_⟩
  intro g hg
  choose T s a using m g hg
  have b : ∀ᶠ S : Finset FaceMode in atTop, ‖T S‖ ≤ √(M*o.loadHalf g) :=
    Eventually.of_forall fun S => Real.le_sqrt_of_sq_le (a S)
  obtain ⟨x,hx,l,hn,h,t⟩ := bounded_cluster b
  have y : WallVacuum.Solves (Exterior v W)
      (fun Z => -facePair (torusMap v.S v.w) (H+v.correction.Y) g Z) x := by
    refine ⟨Lp.memLp _,?_⟩
    intro Z c
    dsimp only
    have n := (c.mem (compact u)).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    rw [← shell_inner x n,real_inner_comm,face_pair u c (g := g) (EventuallyEq.refl _ _)]
    apply tendsto_nhds_unique (t (innerSL ℝ (n.toLp Z)))
    refine ((tendsto_const_nhds.inner ((approximation o g).mono_left h)).neg).congr' ?_
    filter_upwards with S
    change -⟪surface (kernel_cont u c),surface (WallL2.truncate_smooth o g S).continuous⟫ =
      ⟪n.toLp Z,T S⟫
    rw [real_inner_comm (T S),shell_inner,(s S).1.2 _ c]
    dsimp only
    rw [face_pair u c (surface_ae (WallL2.truncate_smooth o g S).continuous)]
  obtain ⟨Y,D,_⟩ := y.unique (compact u)
  refine ⟨Y,D,?_⟩
  have e := D.2 x y
  rw [energy_eq,energy_eq] at e
  rw [← Real.sqrt_mul pM]
  exact (le_of_sq_le_sq e (norm_nonneg _)).trans hx

end Response
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
