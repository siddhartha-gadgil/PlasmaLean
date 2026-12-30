/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingInverse
public import PlasmaLean.Design.CircularMovingGraphAuditWindingClose

/-! # The physical potential on the positive branch of the complex equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {s : ℝ} {l : Labels} {z : Angles} {t : ℂ} {f : ComplexMetric}

theorem lifted_form (j : (l.state z).2.2.1 ≠ 0)
    (e : JetData.energy (f.H t z) (l.state z) = 0) (v : Angles) :
    fderiv ℂ l.W z v =
      Setup.momentum (l.state z) * fderiv ℂ l.X z v - f.H t z (Setup.position (l.state z)) * v.2 := by
  let P := Setup.momentum (l.state z)
  have p : P * fderiv ℂ l.X z (1,0) = fderiv ℂ l.W z (1,0) :=
    div_mul_cancel₀ _ j
  have q : fderiv ℂ l.W z (0,1) =
      P * fderiv ℂ l.X z (0,1) - f.H t z (Setup.position (l.state z)) := by
    change fderiv ℂ l.W z (0,1) - P * fderiv ℂ l.X z (0,1) +
      f.H t z (Setup.position (l.state z)) = 0 at e
    linear_combination e
  have coord (a : Angles →L[ℂ] ℂ) : a v = v.1*a (1,0) + v.2*a (0,1) := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    simp
  rw [coord,coord (fderiv ℂ l.X z),q,← p]
  change _ = P * _ - _
  ring

def potential (l : Labels) (A : Angular) : Angular := fun z => l.W (A z,z.2)

theorem physical_form {A : Angular} (hz : z ∈ strip s)
    (ca : AnalyticAt ℂ A z) (cx : AnalyticAt ℂ l.X (A z,z.2))
    (cw : AnalyticAt ℂ l.W (A z,z.2))
    (ix : ∀ z ∈ strip s, l.X (A z,z.2) = z.1)
    (j : (l.state (A z,z.2)).2.2.1 ≠ 0)
    (e : JetData.energy (f.H t (A z,z.2)) (l.state (A z,z.2)) = 0) :
    let F := potential l A
    let P := Setup.momentum (l.state (A z,z.2))
    fderiv ℂ F z (1,0) = P ∧
    fderiv ℂ F z (0,1) + f.H t z (z.1,P) = 0 := by
  let Q := fun z : Angles => (A z,z.2)
  have d : DifferentiableAt ℂ Q z := ca.differentiableAt.prodMk differentiableAt_snd
  have b : l.X ∘ Q =ᶠ[𝓝 z] Prod.fst :=
    (strip_open _).eventually_mem hz |>.mono (fun y hy => ix y hy)
  have dx := b.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z cx.differentiableAt d,hasFDerivAt_fst.fderiv] at dx
  have dy (v : Angles) : (fderiv ℂ Q z v).2 = v.2 := by
    rw [(ca.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
    rfl
  have k (v : Angles) : fderiv ℂ (potential l A) z v =
      Setup.momentum (l.state (Q z)) * v.1 -
      f.H t z (z.1,Setup.momentum (l.state (Q z))) * v.2 := by
    change fderiv ℂ (l.W ∘ Q) z v = _
    rw [fderiv_comp z cw.differentiableAt d,ContinuousLinearMap.comp_apply,
      lifted_form j e,dy,← ContinuousLinearMap.comp_apply,dx]
    simp only [ComplexMetric.H,Setup.position,show (l.state (Q z)).1 = z.1 from ix z hz,Q]
    rfl
  simp [k,Q]

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
