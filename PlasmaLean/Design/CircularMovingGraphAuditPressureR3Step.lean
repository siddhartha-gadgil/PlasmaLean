/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Constants
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Size

/-! # One Hamilton–Jacobi correction with the two printed strip losses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {η ρ K ω s δ e : ℝ} {g : Labels} {H : Hamiltonian}

theorem Errors.nonneg (b : Errors H ω g s e) (p : 0 < s) : 0 ≤ e :=
  (norm_nonneg _).trans (b (0,0) (by simp [strip,p])).1

theorem Errors.mono {v : ℝ} (b : Errors H ω g s e) (l : e ≤ v) : Errors H ω g s v :=
  fun z hz => ⟨(b z hz).1.trans l,(b z hz).2.trans l⟩

/-- Both Fourier inversions with mean zero, the two period changes and
the exact formulas for the new lift. The `terms` are E, R/J and H_PP/J². -/
def Correction (H : Hamiltonian) (ω : ℝ) (g : Labels) (s δ : ℝ) :=
  let f := terms H g ω
  let v := f.v ω
  let ξ := f.xi ω
  let h := correct H ω g
  mean v = 0 ∧ mean ξ = 0 ∧ mean f.Q ≠ 0 ∧
    (∀ z ∈ strip (s-δ), fderiv ℂ v z ((ω:ℂ),1) = mean f.E - f.E z) ∧
    h.b - g.b = -mean (fun z => f.T z + f.Q z * fderiv ℂ v z (1,0)) / mean f.Q ∧
    h.c - g.c = -mean f.E - (ω:ℂ)*(h.b-g.b) ∧
    (∀ z ∈ strip (s-δ-δ), fderiv ℂ ξ z ((ω:ℂ),1) =
      f.T z + f.Q z * (fderiv ℂ v z (1,0) + (h.b-g.b))) ∧
    ∀ z, h.X z = g.X z + g.jac z * ξ z ∧
      h.W z = g.W z + g.mom z*g.jac z * ξ z + v z + (h.b-g.b)*z.1 + (h.c-g.c)*z.2

namespace Test
variable (a : Test) (c : Controlled H g a.s a.ρ a.K) (b : Errors H a.ω g a.s a.e)
include c b

theorem formula : Correction H a.ω g a.s a.δ := by
  have v := a.valid c b
  let f := terms H g a.ω
  have x : (correct H a.ω g).b - g.b = f.beta a.ω := add_sub_cancel_left _ _
  have u : (correct H a.ω g).c - g.c = f.kappa a.ω := add_sub_cancel_left _ _
  refine ⟨v.energy.2.1,v.winding.2.1,v.ne,?_,x,?_,?_,?_⟩
  · intro z hz
    exact (v.energy.2.2.2 z hz).1.trans (neg_add_eq_sub _ _)
  · rw [x,u]; rfl
  · intro z hz
    rw [x]
    refine (v.winding.2.2.2 z hz).1.trans ?_
    change f.T z + f.Q z*f.va a.ω z + f.beta a.ω * f.Q z =
      f.T z + f.Q z * (f.va a.ω z + f.beta a.ω)
    ring
  · intro z
    rw [x,u]
    exact ⟨rfl,rfl⟩

theorem step (small : a.e ≤ allowance a.η a.ρ a.K * a.δ^12) :
    Change (a.s-4*a.δ) (correct H a.ω g) g
      (stepPrice a.η a.ρ a.K * a.e / a.δ^12) ∧
    Errors H a.ω (correct H a.ω g) (a.s-4*a.δ)
      (stepPrice a.η a.ρ a.K * a.e^2 / a.δ^24) :=
  ⟨(a.changes c b).mono le_rfl a.linear,
   (a.quadratic c b (a.affordable small)).mono a.square⟩

end Test

/-- One correction, uniform in the periodic Hamiltonian, both starting
labels and the retained frequency. All constants precede these data. -/
theorem hjstep (d : η ∈ Ioc (0:ℝ) (1/2)) (p : 0 < ρ) (k : 1 ≤ K) :
    ∃ ε₀ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {H : Hamiltonian} {g : Labels} {ω s δ e : ℝ},
      |ω| ≤ K → ω ∈ retained η 3 → s ≤ 1 → δ ∈ Ioo (0:ℝ) (s/4) →
      Controlled H g s ρ K → Errors H ω g s e → e ≤ ε₀ * δ^12 →
      Correction H ω g s δ ∧ (correct H ω g).Smooth (s-4*δ) ∧
      Size (s-4*δ) (correct H ω g) g (C*e/δ^12) ∧
      Errors H ω (correct H ω g) (s-4*δ) (C*e^2/δ^24) ∧
      (RealOn H g s ρ → g.real → (correct H ω g).real) := by
  refine ⟨_,allowance_pos η p k,10*stepPrice η ρ K,by linarith [step_one η ρ K],?_⟩
  intro H g ω s δ e w j u o c b l
  have ps : 0 < s := by linarith [o.1,o.2]
  let a : Test := ⟨η,ρ,K,ω,s,δ,e,d,p,k,w,j,u,o.1,o.2,b.nonneg ps⟩
  obtain ⟨x,y⟩ := a.step c b l
  have sm := a.smooth c b
  refine ⟨a.formula c b,sm,?_,y.mono ?_,a.real c b⟩
  · exact (x.size sm (restrict_smooth c.smooth
      (show s-4*δ ≤ s by linarith [o.1]))).mono (le_of_eq (by
        change 10*(stepPrice η ρ K * e / δ^12) = _
        ring))
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show stepPrice η ρ K ≤ 10*stepPrice η ρ K by
        linarith [step_one η ρ K]) (sq_nonneg _)) (pow_pos o.1 _).le

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
