/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFluxVariation
public import PlasmaLean.Design.CircularMovingFluxOrientation

/-! # The angular Neumann datum from first-order tangency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace

private theorem chart_scale {A : AnglePoint → AnglePoint} (c : ContDiff ℝ 1 A)
    (r : ℝ) (q : AnglePoint) :
    chartDiv (fun p => r • A p) q = r * chartDiv A q := by
  change fderiv ℝ (r • (fun p => (A p).1)) q (1,0) +
    fderiv ℝ (r • (fun p => (A p).2)) q (0,1) = _
  rw [fderiv_const_smul (c.fst.differentiable one_ne_zero q),
    fderiv_const_smul (c.snd.differentiable one_ne_zero q)]
  simp only [chartDiv,smul_apply,smul_eq_mul,mul_add]

/-- Vanishing of the first derivative of the flux density. -/
def FirstTangency (i : CurvedFace) (B Y : Space → Space) (H : AnglePoint → Space) :=
  let K := i.toTestFace.map
  ∀ q, ⟪Y (K q) + fderiv ℝ B (K q) (H q),
    cross (fderiv ℝ K q (1,0)) (fderiv ℝ K q (0,1))⟫ +
    ⟪B (K q),cross (fderiv ℝ H q (1,0)) (fderiv ℝ K q (0,1))⟫ +
    ⟪B (K q),cross (fderiv ℝ K q (1,0)) (fderiv ℝ H q (0,1))⟫ = 0

variable {i : CurvedFace} {B Y : Space → Space} {H : AnglePoint → Space} {h : AnglePoint → ℝ}

/-- The angular divergence depends only on the normal velocity. -/
theorem FirstTangency.datum (v : FirstTangency i B Y H)
    (cb : ∀ q, DifferentiableAt ℝ B (i.toTestFace.map q))
    (dv : ∀ q, fieldDiv B (i.toTestFace.map q) = 0)
    (cH : ContDiff ℝ 1 H) (ch : ContDiff ℝ 1 h)
    (hn : ∀ q, ⟪H q,i.N q⟫ = h q)
    {A : AnglePoint → AnglePoint} (ca : ContDiff ℝ 1 A)
    (push : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q)) :
    flux i Y = chartDiv (fun q => (i.area q * h q) • A q) := by
  obtain ⟨σ,p,ori⟩ := i.flux_orientation
  have nz : σ ≠ 0 := abs_pos.mp (by rw [p]; exact zero_lt_one)
  funext q
  have u := flux_variation (K := i.toTestFace.map) i.ak.contDiff cH (cb q) (dv q)
  have cm : ContDiff ℝ 1 (fun p => (i.area p * h p) • A p) :=
    (i.area_smooth.mul ch).smul ca
  simp_rw [i.flux_components ori push hn] at u
  rw [chart_scale cm] at u
  have g := v q
  rw [inner_add_left,add_assoc,add_assoc] at g
  rw [add_assoc] at u
  rw [u,ori,real_inner_smul_right] at g
  apply mul_left_cancel₀ nz
  unfold flux
  linarith

end PlasmaLean.Circular.CoilControl.SmoothBoundary
