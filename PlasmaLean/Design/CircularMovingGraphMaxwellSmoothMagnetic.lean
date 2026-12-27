/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothPatch

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Metric Vacuum

def magnetic : Space →L[ℝ] Fiber :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => !₂[(0:ℂ),0,0,b 0,b 1,b 2]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp [Complex.real_smul] }

theorem magnetic_curl {B : Space → Space} (x : Space)
    (d : DifferentiableAt ℝ B x) (z : fieldCurl B x = 0) :
    curlFull (magnetic ∘ B) x = 0 := by
  have e := curlOp_eq_zero_iff _ |>.mp z
  simp only [curlFull,Pi.add_apply,curlPart,fderiv_comp x magnetic.differentiableAt d,
    magnetic.fderiv,ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i <;> simp [block,magnetic,coord] <;>
    (simp [coordVec] at e; grind)

theorem local_eq {a : Space} {R : ℝ} {u v : State}
    (e : ∀ᵐ x, x ∈ ball a R → u x = v x) : localization a R (u-v) = 0 := by
  rw [map_sub,sub_eq_zero]
  apply Lp.ext
  filter_upwards [localized a R u,localized a R v,e] with x i j b
  change localize a R u x = localize a R v x
  rw [i,j]
  by_cases m : x ∈ ball a R
  · rw [indicator_of_mem m,indicator_of_mem m,b m]
  rw [indicator_of_notMem m,indicator_of_notMem m]

theorem patch {Ω : Set Space} {a : Space} {R : ℝ} {B : Space → Space} {u : State}
    (op : IsOpen Ω) (sub : closedBall a R ⊆ Ω) (c : ContDiffOn ℝ 1 B Ω)
    (z : ∀ x ∈ ball a R, fieldCurl B x = 0)
    (e : ∀ᵐ x, x ∈ ball a R → u x = magnetic (B x)) : WaveZone.Stationary u a R := by
  obtain ⟨G,d,k,h⟩ := CurvedFace.cut_regular (isCompact_closedBall a R) op sub (by norm_num) c
  let g := magnetic ∘ G
  have cg : ContDiff ℝ 1 g := magnetic.contDiff.comp d
  have kg : HasCompactSupport g := k.comp_left (map_zero magnetic)
  have m : MemLp g 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  have b := curl_reg cg kg
  have n : MemLp (curlFull g) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  refine ⟨m.toLp _, n.toLp _, classical_graph cg kg m.coeFn_toLp n.coeFn_toLp, local_eq ?_,?_⟩
  · filter_upwards [e,m.coeFn_toLp] with x j i r
    rw [j r,i]
    exact congrArg magnetic (h x (ball_subset_closedBall r)).self_of_nhds.symm
  rw [← sub_zero (n.toLp _)]
  apply local_eq
  filter_upwards [n.coeFn_toLp,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with x j i r
  rw [j,i]
  apply magnetic_curl x (d.differentiable (by simp) x)
  rw [fieldCurl,(h x (ball_subset_closedBall r)).fderiv_eq]
  exact z x r

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
