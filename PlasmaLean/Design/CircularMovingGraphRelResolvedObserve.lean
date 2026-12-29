/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedLifetime

/-! # Uniform local observation bounds on translated balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}

open LaunchCap Pulse
variable (r : Run v pw pl e T p P P₀ R N Q L s f₀ k h δ)

theorem Run.local_bound (b : LaunchCap.Bounds v.v v.H C₀) (unit : k.UnitAt ε)
    {Z : ℝ} (pos : 0 ≤ Z) (cap : ∀ t ∈ Icc 0 r.time, P.A+t*N ≤ Z)
    (z : Space) (a : ℝ) (pr : 0 ≤ a) (t : MaxwellGroup.Window r.time) :
    ‖localization z a (prefixHistory r.le r.u t)‖ ≤ fieldBudget C₀ r.time Z L e a := by
  refine (CapLocal.local_field k r.pulse.evolution (mass unit) pos cap r.support z a t).trans ?_
  refine (add_le_add_left (CapLocal.local_cap z le_rfl b.pos (initial_bound b pw pl)) _).trans ?_
  unfold fieldBudget
  rw [Measure.addHaar_real_ball volume z (add_nonneg pr r.pos.le),
    Measure.addHaar_real_ball volume 0 (add_nonneg pr r.pos.le)]

theorem Run.observed (b : LaunchCap.Bounds v.v v.H C₀) (unit : k.UnitAt ε) (ph : ε ≤ 1)
    {Z : ℝ} (pos : 0 ≤ Z) (cap : ∀ t ∈ Icc 0 r.time, P.A+t*N ≤ Z)
    (z : Space) (a : ℝ) (pr : 0 ≤ a) (t : ℝ) :
    (∫ x in ball z a, ‖(E k r.pos.le (prefixHistory r.le r.u)).val t x‖^2) +
      (∫ x in ball z a, ‖(B k r.pos.le r.D (prefixHistory r.le r.u)).val t x‖^2) ≤
      observedBudget C₀ r.time Z L e a := by
  have i₀ := r.local_bound b unit pos cap z (a+1) (by positivity) (projIcc 0 r.time r.pos.le t)
  have j (x : Space) (hx : 1 < ‖x‖) := unit.radius x (ph.trans hx.le)
  have m : (∫ x in ball z a, ‖r.D.val t x‖^2) ≤ volume.real (ball (0:Space) a) * C₀^2 := by
    have i : IntegrableOn (fun _ : Space => C₀^2) (ball z a) := integrableOn_const measure_ball_lt_top.ne
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i
      (ae_of_all _ fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (b.background unit r.background t x) 2)).trans ?_
    rw [setIntegral_const,smul_eq_mul,Measure.addHaar_real_ball volume z pr,
      Measure.addHaar_real_ball volume 0 pr]
  refine (add_le_add (CapLocal.readE_local k r.pos.le (prefixHistory r.le r.u) (mass unit) j z a t)
    (CapLocal.readB_local k r.pos.le (prefixHistory r.le r.u) r.D (mass unit) j z a t)).trans ?_
  unfold observedBudget
  dsimp only
  gcongr

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
