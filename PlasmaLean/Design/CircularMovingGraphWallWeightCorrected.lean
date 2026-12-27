/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallWeightMetric
public import PlasmaLean.Design.CircularMovingCrossGauss

/-! # Weighted minimization and linear response in a fixed conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

variable {D Ω P : Set Space} {B V H : Space → Space}

theorem corrected_visible (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (vac : VacuumField Ω H) (sub : closure D ⊆ Ω)
    (a : HarmonicSide P) (ext : D ⊆ P)
    (m : MemLp (H+a.Y) 2 (volume.restrict D)) :
    m.toLp _ ∈ (invisibleSpace D)ᗮ := by
  have h : ClosedTest (closure D) H := ⟨Ω,vac.isOpen,sub,
    vac.contDiffOn.of_le (by norm_num),vac.curl_eq_zero⟩
  have hm := (h.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have mh : hm.toLp H ∈ (invisibleSpace D)ᗮ := by
    intro z hz
    rw [shell_inner]
    exact (mem_iff cp z).mp hz _ h
  have g : m.toLp _ - hm.toLp H ∈ (invisibleSpace D)ᗮ := by
    apply gradient_visible cp md isOpen_univ (subset_univ _) a.cu.contDiffOn
    filter_upwards [Lp.coeFn_sub (m.toLp _) (hm.toLp H),m.coeFn_toLp,hm.coeFn_toLp,
      ae_restrict_mem md] with x e f k hx
    rw [e,Pi.sub_apply,f,k,Pi.add_apply,add_sub_cancel_left]
    exact ext_inner_right ℝ fun v => (a.grad x (ext hx) v).symm.trans inner_gradient_left.symm
  exact (Submodule.sub_mem_iff_left _ mh).mp g

theorem corrected_local (vac : VacuumField Ω H) (sub : closure D ⊆ Ω)
    (a : HarmonicSide P) (ext : D ⊆ P) (closed : closure (interior P) = P) :
    ContDiffOn ℝ 1 (H+a.Y) Ω ∧ (∀ x ∈ D, fieldCurl (H+a.Y) x = 0) ∧
    ∀ x ∈ D, fieldDiv (H+a.Y) x = 0 := by
  have e : fieldCurl a.Y = curlCLM ∘ fderiv ℝ a.Y := by
    funext x
    rw [fieldCurl,Forms.curlOp_eq_curl]
    rfl
  have c : Continuous (fieldCurl a.Y) := by
    rw [e]
    exact curlCLM.continuous.comp (a.cy.continuous_fderiv one_ne_zero)
  have z : EqOn (fieldCurl a.Y) 0 (interior P) := fun _ hx => a.curl_interior hx
  have zz := z.closure c continuous_const
  rw [closed] at zz
  refine ⟨(vac.contDiffOn.of_le (by norm_num)).add a.cy.contDiffOn,?_⟩
  have both (x) (hx : x ∈ D) : fieldCurl (H+a.Y) x = 0 ∧ fieldDiv (H+a.Y) x = 0 := by
    have hy := sub (subset_closure hx)
    have d := (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
    rw [fieldCurl,fieldDiv,fderiv_add d (a.cy.differentiable one_ne_zero x)]
    constructor
    · have p := vac.curl_eq_zero _ hy
      have q : fieldCurl a.Y x = 0 := zz (ext hx)
      rw [fieldCurl,Forms.curlOp_eq_curl] at p q
      rw [Forms.curlOp_eq_curl]
      exact (map_add curlCLM _ _).trans (by rw [show curlCLM _ = 0 from p,zero_add]; exact q)
    · have p := vac.div_eq_zero _ hy
      have q := a.harm x (ext hx)
      have add (f g : Space →L[ℝ] Space) (y : Space) : (f+g) y = f y + g y := rfl
      simp only [fieldDiv,divOp,add,PiLp.add_apply,
        Finset.sum_add_distrib] at p q ⊢
      rw [p,q,zero_add]
  exact ⟨fun x h => (both x h).1,fun x h => (both x h).2⟩

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
