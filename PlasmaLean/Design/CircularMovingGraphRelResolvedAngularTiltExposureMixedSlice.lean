/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedCap

/-! # A tritium generator limit uniform on sublinear backgrounds -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison

theorem scaled_slice (h : Profile X) (i : Fin 6) {ρ : ℝ}
    (r : 0 < ρ) (A T : ℝ) (q : Tendsto (fun y => Q y / y) atTop (𝓝 0)) (e : 0 < η) :
    ∀ᶠ y : ℝ in atTop, ∀ α, Band R Q y α →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ closedBall (0:Space) A,
        ∀ p : Space, ‖p‖ ∈ Icc ρ A →
        |jump (clock α) δ (X s) (x,i,p) - y * lap (X s) (x,i,p)| ≤ y * η := by
  let f (z : ℝ × Space) (p : Space) := X z.1 (z.2,i,p)
  have c : ContDiff ℝ 2 (Function.uncurry f) :=
    ((h.smooth i).comp (show ContDiff ℝ ∞ (fun z : (ℝ × Space) × Space =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).of_le (by simp)
  have k := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_closedBall (0:Space) A)
  obtain ⟨C,u,b⟩ := cap f k r A c
  filter_upwards [eventually_gt_atTop 0, (q.mul_const C).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact half_pos e))] with y py g α d
  obtain ⟨v,j,w⟩ := Pulse.Retarded.Tilt.operator_uniform f _ k
    (L:=A) r (d.pos i) (fun _ _ _ _ => c.contDiffAt) (y*(η/2)) (by positivity)

  filter_upwards [Ioc_mem_nhdsGT j] with δ l s m x hx p n
  let D := Bath.AngleTest.lap (f (s,x)) p
  have a : |α i - y * primary 1 i| ≤ Q y := by
    by_cases z : i = 1
    · subst i
      simpa [primary,d.tritium] using ((d.pos 0).trans (d.bound 0 (by decide)))
    simpa [primary,z,abs_of_nonneg (d.pos i)] using d.bound i z
  have sub : |α i / ‖p‖^3 * D - y * (primary 1 i / ‖p‖^3 * D)| ≤ y*(η/2) := by
    rw [show α i / ‖p‖^3 * D - y * (primary 1 i / ‖p‖^3 * D) =
      (α i - y*primary 1 i) * (D / ‖p‖^3) by ring,abs_mul]
    refine (mul_le_mul a (b (s,x) ⟨m,hx⟩ p n) (abs_nonneg _) ((abs_nonneg _).trans a)).trans ?_
    rw [div_mul_eq_mul_div] at g
    exact ((div_le_iff₀ py).mp g.le).trans_eq (mul_comm _ _)
  refine (abs_sub_le _ (α i / ‖p‖^3 * D) _).trans ?_
  exact (add_le_add (w δ l (s,x) ⟨m,hx⟩ p n) sub).trans_eq (by ring)

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
