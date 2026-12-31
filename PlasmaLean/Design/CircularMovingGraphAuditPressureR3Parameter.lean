/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Osgood

/-! # Analytic parameter dependence of a bounded lift and its first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- A parameter need only act holomorphically for each fixed argument. -/
structure Separate (g : Lift) (U : Set ℂ) (s : ℝ) : Prop where
  X : ∀ z ∈ strip s, ∀ t ∈ U, DifferentiableAt ℂ (fun v => (g v).X z) t
  W : ∀ z ∈ strip s, ∀ t ∈ U, DifferentiableAt ℂ (fun v => (g v).W z) t

def Varies (H : ℂ → Hamiltonian) (g : Lift) (U : Set ℂ) (s ρ : ℝ) :=
  ∀ t ∈ U, ∀ z ∈ strip s, ∀ x ∈ ball (atLift (g t) z) ρ,
    DifferentiableAt ℂ (fun v => H v x) t

structure Joint (g : Lift) (U : Set ℂ) (s : ℝ) : Prop where
  X : AnalyticOnNhd ℂ (fun p : Phase => (g p.1).X p.2) (U ×ˢ strip s)
  W : AnalyticOnNhd ℂ (fun p : Phase => (g p.1).W p.2) (U ×ˢ strip s)
  state : AnalyticOnNhd ℂ (fun p : Phase => (g p.1).state p.2) (U ×ˢ strip s)
  b : AnalyticOnNhd ℂ (fun t => (g t).b) U
  c : AnalyticOnNhd ℂ (fun t => (g t).c) U

variable {U : Set ℂ} {s ρ K : ℝ} {g : Lift} {H : ℂ → Hamiltonian}

theorem partial_joint {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : ℂ → V → ℂ} {x : ℂ × V} (h : AnalyticAt ℂ (Function.uncurry F) x) (v : V) :
    AnalyticAt ℂ (fun p : ℂ × V => fderiv ℂ (F p.1) p.2 v) x := by
  have a := ((ContinuousLinearMap.apply ℂ ℂ ((0,v) : ℂ × V)).analyticAt _).comp h.fderiv
  apply a.congr
  filter_upwards [h.eventually_analyticAt] with p hp
  have u := hp.differentiableAt.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  exact (DFunLike.congr_fun u.fderiv v).symm

namespace Separate
variable (m : Separate g U s) (o : IsOpen U)
    (c : ∀ t ∈ U, ChartBounds (H t) (g t) s ρ K)
include m o c

theorem x_joint : AnalyticOnNhd ℂ (fun p : Phase => (g p.1).X p.2) (U ×ˢ strip s) :=
  joint (F := fun t => (g t).X) o (strip_open s) m.X
    (fun t ht z hz => ((c t ht).smooth.x z hz).differentiableAt (by norm_num))
    (B := 2*K) (fun t ht z hz => complex_axes_bound
      ((c t ht).frame z hz).xa ((c t ht).frame z hz).xu)

theorem w_joint : AnalyticOnNhd ℂ (fun p : Phase => (g p.1).W p.2) (U ×ˢ strip s) :=
  joint (F := fun t => (g t).W) o (strip_open s) m.W
    (fun t ht z hz => ((c t ht).smooth.w z hz).differentiableAt (by norm_num))
    (B := 2*K) (fun t ht z hz => complex_axes_bound
      ((c t ht).frame z hz).wa ((c t ht).frame z hz).wu)

theorem joint_state :
    AnalyticOnNhd ℂ (fun p : Phase => (g p.1).state p.2) (U ×ˢ strip s) := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ (o.prod (strip_open s))
  intro p hp
  have x := m.x_joint o c _ hp
  have w := m.w_joint o c _ hp
  have dx (v) := (partial_joint (F := fun t => (g t).X) x v).differentiableAt
  have dw (v) := (partial_joint (F := fun t => (g t).W) w v).differentiableAt
  exact (x.differentiableAt.prodMk ((dx _).prodMk ((dx _).prodMk
    ((dw _).prodMk (dw _))))).differentiableWithinAt

theorem jointly (ps : 0 < s) : Joint g U s := by
  refine ⟨m.x_joint o c,m.w_joint o c,m.joint_state o c,?_,?_⟩
  · have a := m.W (2*π,0) (by simp [strip,ps])
    have b := m.W (0,0) (by simp [strip,ps])
    have q : (2:ℂ) * π ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    apply DifferentiableOn.analyticOnNhd _ o
    have d : DifferentiableOn ℂ (fun t => ((g t).W (2*π,0) - (g t).W (0,0))/(2*π)) U :=
      fun t ht => (((a t ht).sub (b t ht)).div_const _).differentiableWithinAt
    apply d.congr
    intro t ht
    have b' := (c t ht).smooth.wa 0 0
    rw [zero_add] at b'
    rw [b',add_sub_cancel_left,mul_div_cancel_left₀ _ q]
  · have a := m.W (0,2*π) (by simp [strip,ps])
    have b := m.W (0,0) (by simp [strip,ps])
    have q : (2:ℂ) * π ≠ 0 := by exact_mod_cast two_pi_pos.ne'
    apply DifferentiableOn.analyticOnNhd _ o
    have d : DifferentiableOn ℂ (fun t => ((g t).W (0,2*π) - (g t).W (0,0))/(2*π)) U :=
      fun t ht => (((a t ht).sub (b t ht)).div_const _).differentiableWithinAt
    apply d.congr
    intro t ht
    have b' := (c t ht).smooth.wu 0 0
    rw [zero_add] at b'
    rw [b',add_sub_cancel_left,mul_div_cancel_left₀ _ q]

end Separate

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
