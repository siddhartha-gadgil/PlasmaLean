/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellSpatial
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMagnetic
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabKinetic

/-! # A stationary background on the observation region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {u w : MaxwellGroup.State} {t : ℝ} {D : Set Space} {g : ℝ → MaxwellGroup.State}

theorem patch_constant (c : IsCompact D) (h : MaxwellGroup.Fiber) :
    ∃ u w, Graph u w ∧ (∀ᵐ x, x ∈ D → u x = h) ∧ (∀ᵐ x, x ∈ D → w x = 0) := by
  obtain ⟨b,d,k,e⟩ := CurvedFace.cut_regular c isOpen_univ (subset_univ _)
    (show (1:ℕ∞ω) ≤ 2 by norm_num) (contDiff_const (c := h)).contDiffOn
  have m : MemLp b 2 volume := d.continuous.memLp_of_hasCompactSupport k
  have a := curl_reg d k
  have n : MemLp (curlFull b) 2 volume :=
    (((a 0).1.add (a 1).1).add (a 2).1).memLp_of_hasCompactSupport
      (((a 0).2.add (a 1).2).add (a 2).2)
  refine ⟨m.toLp _,n.toLp _,classical_graph d k m.coeFn_toLp n.coeFn_toLp,?_,?_⟩
  · filter_upwards [m.coeFn_toLp] with x j hx
    exact j.trans (e x hx).self_of_nhds
  · filter_upwards [n.coeFn_toLp] with x j hx
    rw [j]
    have z : fderiv ℝ b x = 0 := by rw [(e x hx).fderiv_eq,fderiv_const_apply]
    have f (i : Fin 3) : curlPart i b x = 0 := by
      rw [curlPart,z]
      exact (blockL (coord i)).map_zero
    simp [curlFull,f]

private theorem reverse_primitive (a : Graph u w) (t : ℝ) :
    (∫ s in (0:ℝ)..t, MaxwellGroup.free (-s) (-w)) = MaxwellGroup.free (-t) u - u := by
  have d (s : ℝ) : HasDerivAt (fun r => MaxwellGroup.free (-r) u)
      (MaxwellGroup.free (-s) (-w)) s := by
    rw [map_neg]
    have h := (a.derivative (-s)).scomp s (hasDerivAt_id' s).neg
    simp only [one_smul,neg_smul] at h
    exact h
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (fun s _ => d s)
    ((MaxwellGroup.back_cont (continuous_const (y := -w))).intervalIntegrable 0 t)
  rw [neg_zero,free_zero] at e
  exact e

theorem stationary_add (a : Graph u w) (v : MaxwellGroup.State)
    (i : IntervalIntegrable g volume 0 t) :
    forced (v+u) (fun s => g s + -w) t = forced v g t + u := by
  have e : interaction (v+u) (fun s => g s + -w) t =
      interaction v g t + MaxwellGroup.free (-t) u := by
    simp only [interaction,map_add]
    rw [intervalIntegral.integral_add (back_int i)
      ((MaxwellGroup.back_cont (continuous_const (y := -w))).intervalIntegrable 0 t),
      reverse_primitive a]
    abel
  rw [forced,e,map_add,← MaxwellGroup.group,add_neg_cancel,free_zero]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
