/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Periodic

/-! # Terminal lift, real trace and exact stationarity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {H : Hamiltonian} {g : Labels} {d : Course} {s ω : ℝ}

private theorem periodic_limit {f : ℕ → Labels} {w : ℕ → ℝ} (h : ∀ n, (f n).Smooth (w n))
    (x : DifferentiableOn ℂ (collect f).X (strip s))
    (v : DifferentiableOn ℂ (collect f).W (strip s)) : (collect f).Smooth s := by
  apply smooth_of_holomorphic x v
  · intro a b
    have e : (fun n => xp (f n) (a+2*π,b)) = fun n => xp (f n) (a,b) := by
      funext n
      simp only [xp,(h n).xa]
      ring
    simp only [collect,e]
    ring
  · intro a b
    have e : (fun n => xp (f n) (a,b+2*π)) = fun n => xp (f n) (a,b) := by
      funext n
      simp only [xp,(h n).xu]
    simp only [collect,e]
  · intro a b
    have e : (fun n => wp (f n) (a+2*π,b)) = fun n => wp (f n) (a,b) := by
      funext n
      simp only [wp,(h n).wa]
      ring
    simp only [collect,e]
    ring
  · intro a b
    have e : (fun n => wp (f n) (a,b+2*π)) = fun n => wp (f n) (a,b) := by
      funext n
      simp only [wp,(h n).wu]
      ring
    simp only [collect,e]
    ring

theorem Start.smooth (a : Start d H g) : (solution H d.ω g).Smooth (d.s/2) :=
  periodic_limit (f := path H d.ω g) (w := width d.s) (fun n => (a.stage n).smooth)
    (fun z hz => (a.labels.1 z hz).1.differentiableWithinAt)
    (fun z hz => (a.labels.2 z hz).1.differentiableWithinAt)

theorem Start.trace (a : Start d H g) (r : RealOn H g d.s d.ρ) (m : g.real) :
    (solution H d.ω g).real := by
  have p := half_pos d.stripSize.1
  have q (x y : ℝ) : ((x:ℂ),(y:ℂ)) ∈ strip (d.s/2) := by simp [strip,p]
  constructor
  · intro x y
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      ((a.labels.1 _ (q x y)).2.1)) (tendsto_const_nhds.congr'
      (.of_forall fun n => ((a.real r m n).1 x y).symm))
  · intro x y
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      ((a.labels.2 _ (q x y)).2.1)) (tendsto_const_nhds.congr'
      (.of_forall fun n => ((a.real r m n).2 x y).symm))

theorem solution_fixed (p : 0 < s) (b : Errors H ω g s 0) : solution H ω g = g := by
  have h : correct H ω g = g := by
    obtain ⟨v,x,y,u⟩ := Newton.stationary (ω := ω) (b := terms H g ω) p
      (fun _ hz => norm_le_zero_iff.mp (b _ hz).1) (fun z hz => by
        change (jets H g ω z).R / g.jac z = 0
        rw [norm_le_zero_iff.mp (b _ hz).2,zero_div])
    unfold correct Labels.advance updateX updateW
    simp [v,x,y,u]
  have e : path H ω g = fun _ => g := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [path,ih]; exact h
  have y (x : ℂ) : limUnder atTop (fun _ : ℕ => x) = x := tendsto_const_nhds.limUnder_eq
  have X : (fun z => xp g z + z.1) = g.X := by funext z; simp [xp]
  have W : (fun z => wp g z + g.b*z.1 + g.c*z.2) = g.W := by
    funext z
    unfold wp
    ring
  simp only [solution,e,collect,y,X,W]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
