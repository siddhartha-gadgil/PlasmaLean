/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripLift

/-! # Periodic representatives on the open Hamiltonian domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}
variable {U : Set Phase} {v : Phase}

/-- A periodic domain need only contain the polydiscs centred on the
initial lift. The given function can be arbitrary outside it. -/
structure LocalPeriodic (H : Hamiltonian) (U : Set Phase) : Prop where
  op : IsOpen U
  dx : ∀ u x p : ℂ, (u,x+2*π,p) ∈ U ↔ (u,x,p) ∈ U
  du : ∀ u x p : ℂ, (u+2*π,x,p) ∈ U ↔ (u,x,p) ∈ U
  x : ∀ u x p : ℂ, (u,x,p) ∈ U → H (u,x+2*π,p) = H (u,x,p)
  u : ∀ u x p : ℂ, (u,x,p) ∈ U → H (u+2*π,x,p) = H (u,x,p)

def extendH (U : Set Phase) (H : Hamiltonian) : Hamiltonian := U.indicator H

theorem LocalPeriodic.extend (p : LocalPeriodic H U) : Periodic (extendH U H) := by
  constructor
  · intro u x m
    by_cases h : (u,x,m) ∈ U
    · simp [extendH,p.dx,h,p.x _ _ _ h]
    simp [extendH,p.dx,h]
  intro u x m
  by_cases h : (u,x,m) ∈ U
  · simp [extendH,p.du,h,p.u _ _ _ h]
  simp [extendH,p.du,h]

theorem extendH_agrees (op : IsOpen U) (hv : v ∈ U) :
    extendH U H =ᶠ[𝓝 v] H :=
  (op.eventually_mem hv).mono fun _ h => indicator_of_mem h _

theorem part_congr (h : G =ᶠ[𝓝 v] H) : part G v = part H v := by
  have e : (fun y : Angles => G (v.1,y)) =ᶠ[𝓝 v.2] fun y => H (v.1,y) :=
    h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto v.2)
  unfold part
  rw [e.fderiv_eq]

theorem part_germ (h : G =ᶠ[𝓝 v] H) : part G =ᶠ[𝓝 v] part H :=
  h.eventuallyEq_nhds.mono fun _ k => part_congr k

theorem extend_jac (hz : z ∈ strip s) : (extendLift s g).jac z = g.jac z := by
  rw [Labels.jac,Labels.jac,(extend_x (g := g) hz).fderiv_eq]

theorem extend_Q (hz : z ∈ strip s) (e : G =ᶠ[𝓝 (atLift g z)] H) :
    Q G (extendLift s g) z = Q H g z := by
  rw [Q,Q,extend_atLift hz,extend_jac hz,part_congr (part_germ e)]

theorem mean_congr_on {f k : Angular} (ps : 0 < s) (h : EqOn f k (strip s)) :
    mean f = mean k := by
  unfold mean coeff2 row
  have a (y : ℝ) : (fun x : ℝ => f (x,y)) = (fun x : ℝ => k (x,y)) :=
    funext fun _ => h (by simp [strip,ps])
  simp_rw [a]

theorem errors_germ (ω : ℝ) (e : G =ᶠ[𝓝 (atLift g z)] H) :
    (jets G g ω z).E = (jets H g ω z).E ∧ (jets G g ω z).R = (jets H g ω z).R := by
  have he : slice G z (g.phase z) = slice H z (g.phase z) := e.eq_of_nhds
  have hp : slice (part G) z (g.phase z) = slice (part H) z (g.phase z) := part_congr e
  simp only [jets,JetData.E,JetData.R,Labels.jet,he,hp,and_self]

theorem extend_errors (hz : z ∈ strip s) (ω : ℝ) :
    (jets H (extendLift s g) ω z).E = (jets H g ω z).E ∧
    (jets H (extendLift s g) ω z).R = (jets H g ω z).R := by
  simp only [jets,JetData.E,JetData.R,Labels.jet,Labels.phase,Labels.mom,extend_jac hz,
    (extend_x (g := g) hz).eq_of_nhds,(extend_x (g := g) hz).fderiv_eq,
    (extend_w (g := g) hz).fderiv_eq,and_self]

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
