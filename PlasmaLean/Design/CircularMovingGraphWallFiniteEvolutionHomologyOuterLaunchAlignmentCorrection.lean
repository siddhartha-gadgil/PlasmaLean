/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAlignmentRatio

/-! # Compensating the limiting generator by a genuine hull symmetry -/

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

namespace Pose

open Triple Symmetry

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}
variable {S : ℕ → Frame} {A : Space →L[ℝ] Space} {c : Space}


theorem act_sub (P B : Frame) (x : Space) :
    act (P-B) x = act P x - act B x := by
  change P.1 x - B.1 x + (P.2 - B.2) = P.1 x + P.2 - (B.1 x + B.2)
  abel

theorem act_smul (t : ℝ) (P : Frame) (x : Space) :
    act (t • P) x = t • act P x := by simp [act,smul_add]

theorem act_ext (h : ∀ x, act B x = act P x) : B = P := by
  apply sub_eq_zero.mp
  exact act_zero fun x => by rw [act_sub,h x,sub_self]

def post (A : Space →L[ℝ] Space) (c : Space) (t : ℝ) (P : Frame) : Frame :=
  ((Symmetry.turn A t).comp P.1,spinMap A c t P.2)

def step (A : Space →L[ℝ] Space) (c : Space) (P : Frame) : Frame :=
  (A.comp P.1,A (P.2-c))

theorem post_act (A : Space →L[ℝ] Space) (c : Space) (t : ℝ) (P : Frame) (x : Space) :
    act (post A c t P) x = Symmetry.spin A c t (act P x) := by
  change Symmetry.turn A t (P.1 x) + (Symmetry.turn A t (P.2-c) + c) = Symmetry.turn A t (P.1 x + P.2 - c) + c
  rw [← add_assoc,← map_add,add_sub_assoc]

theorem step_act (A : Space →L[ℝ] Space) (c : Space) (P : Frame) (x : Space) :
    act (step A c P) x = A (act P x - c) := by
  change A (P.1 x) + A (P.2-c) = A (P.1 x + P.2 - c)
  rw [← map_add,add_sub_assoc]

theorem post_fixed (g : Skew A) (h : Symmetry.Preserves D A c)
    (j : Fixed (body D) P) (t : ℝ) : Fixed (body D) (post A c t P) := by
  have e : act (post A c t P) = ⇑(Symmetry.spin A c t) ∘ act P :=
    funext (post_act A c t P)
  refine ⟨by rw [e]; exact (g.isometry c t).comp j.iso,?_⟩
  rw [e,image_comp,j.shape,h t]

theorem post_diff (A : Space →L[ℝ] Space) (c : Space) (P : Frame) (t : ℝ) :
    t⁻¹ • (post A c t P - P) = step (_root_.slope (Symmetry.turn A) 0 t) c P := by
  apply act_ext
  intro x
  rw [act_smul,act_sub,post_act,step_act,slope_def_module,Symmetry.turn_zero,sub_zero]
  change t⁻¹ • (Symmetry.turn A t (act P x-c) + c - act P x) =
    t⁻¹ • (Symmetry.turn A t (act P x-c) - (act P x-c))
  congr 1
  abel

theorem post_limit (a : Tendsto S atTop (𝓝 P))
    (d : Tendsto r atTop (𝓝[≠] (0:ℝ))) (A : Space →L[ℝ] Space) (c : Space) :
    Tendsto (fun i => (r i)⁻¹ • (post A c (r i) (S i) - S i))
      atTop (𝓝 (step A c P)) := by
  have h : HasDerivAt (Symmetry.turn A) A 0 := by
    have j : HasDerivAt (Symmetry.turn A) (Symmetry.turn A 0 * A) 0 := hasDerivAt_exp_smul_const A (0:ℝ)
    rwa [Symmetry.turn_zero,one_mul] at j
  have m := (hasDerivAt_iff_tendsto_slope.mp h).comp d
  have k : Continuous (fun z : (Space →L[ℝ] Space) × Frame => step z.1 c z.2) :=
    (continuous_fst.clm_comp continuous_snd.fst).prodMk
      (continuous_fst.clm_apply (continuous_snd.snd.sub continuous_const))
  exact (k.continuousAt.tendsto.comp (m.prodMk_nhds a)).congr'
    (Eventually.of_forall fun i => (post_diff A c (S i) (r i)).symm)

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
