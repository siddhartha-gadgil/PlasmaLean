/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakDipole
public import PlasmaLean.Design.CircularMovingEnergyGradient
public import PlasmaLean.Design.CircularMovingRowPressure

/-! # Dipole reciprocity in the completed gradient space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace

private theorem curl_regular {A : Space → Space} (ca : ContDiff ℝ 2 A)
    (k : HasCompactSupport A) : ContDiff ℝ 1 (fieldCurl A) ∧ HasCompactSupport (fieldCurl A) := by
  have dc : ContDiff ℝ 1 (fieldCurl A) := by
    have eq : fieldCurl A = curlCLM ∘ fderiv ℝ A := by
      funext x
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (ca.fderiv_right (by norm_num))
  have kc : HasCompactSupport (fieldCurl A) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [fieldCurl,hx,curlOp]
  exact ⟨dc,kc⟩

theorem energy_curl (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {A : Space → Space} (ca : ContDiff ℝ 2 A)
    (k : HasCompactSupport A) (a : HarmonicSide (core i.R i.z)ᶜ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,a.Y x⟫) =
      SmoothBoundary.cell (flux i (fieldCurl A) * (a.u ∘ i.toTestFace.map)) := by
  obtain ⟨dc,kc⟩ := curl_regular ca k
  let H := fun x => a.u x • fieldCurl A x
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have dg : EqOn (fieldDiv H) (fun x => ⟪fieldCurl A x,a.Y x⟫) (core i.R i.z)ᶜ := by
    intro x hx
    unfold H
    rw [fieldDiv_smul (a.cu.differentiable one_ne_zero x) (dc.differentiable one_ne_zero x),
      curl_solenoidal ca,mul_zero,add_zero]
    exact (a.grad x hx (fieldCurl A x)).trans (real_inner_comm _ _)
  rw [← setIntegral_congr_fun (μ := volume) op.measurableSet.compl dg]
  rw [exterior_gauss i out axis cp (show ContDiff ℝ 1 H from a.cu.smul dc)
    (show HasCompactSupport H from HasCompactSupport.smul_left (f := a.u) kc),
    cell_eq ((flux_cont i dc.continuous).mul (show Continuous (a.u ∘ i.toTestFace.map) from a.cu.continuous.comp i.ak.continuous))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,H,Pi.mul_apply,Function.comp_apply,real_inner_smul_left]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
