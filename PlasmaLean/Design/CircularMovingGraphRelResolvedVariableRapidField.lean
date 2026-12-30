/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidCount

/-! # Uniform calibration at a rate-dependent strip width -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Rapid
open Interface
variable {O : Set Space} {t X₀ X₁ : ℝ}


variable {C₀ : ℝ}

theorem launch_price (h : ExactFields r K) (bd : LaunchCap.Bounds v.v v.H C₀)
    (reg : Cuts.Regular D) (n : Window k i (SI.light*Λ) P ρ)
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G)
    (area : volume.real (shell k (SI.light*Λ) ρ ∩ D) ≤ (SI.light*Λ)^2 * H) :
    launchCost r k D ρ (H * initialPrice ε (‖readB‖ * C₀ + C₀) G) := by
  let F := ‖magneticUnit ε‖ * (‖readB‖ * C₀ + C₀) + G
  have j : ∀ᵐ z ∂volume.restrict (shell k (SI.light*Λ) ρ ∩ D),
      ‖r.system.B 0 z - B ((SI.light*Λ)⁻¹ • z)‖ ≤ F := by
    filter_upwards [ae_restrict_mem ((shell_meas k _ ρ).inter reg.op.measurableSet)] with z p
    refine (norm_sub_le _ _).trans (add_le_add ?_ (a _ (n.near p.1)))
    rw [(h.fixed 0 z (Or.inl rfl)).2,norm_smul]
    exact mul_le_mul_of_nonneg_left (total_pointwise bd d.width d.length _) (norm_nonneg _)
  have m := launch_bound r reg n j
  have l := mul_pos light_pos d.length
  refine ⟨m.1,m.2.trans (div_le_div_of_nonneg_right ?_ l.le)⟩
  exact (div_le_iff₀ (pow_pos l 2)).mpr ((mul_le_mul_of_nonneg_right area
    (sq_nonneg F)).trans_eq (by unfold initialPrice F; ring))

theorem measured_count (h : ExactFields r K) (f : r.Bulk η ζ Θ)
    (bd : LaunchCap.Bounds v.v v.H C₀)
    (s : Located k O U H₀) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system i R)
    (cert : Moving k i L a₀) (v₀ : Speed i L V) (j : BirthBound b L N Q)
    (l : 1 ≤ SI.light*Λ) (p : 1 ≤ t) (eq : α i.castSucc.castSucc = t)
    (p₀ : 0 < a₀) (small : 10*a₀ < k.δ * (SI.light*Λ)) (thin : 6*a₀ ≤ SI.light*Λ)
    (a : ∀ z ∈ k.strip (k.δ/2), ‖B z‖ ≤ G) :
    R.real (reaching U (SI.light*Λ)) ≤ (SI.light*Λ)^2 *
      combinedPrice (areaPrice b L N Q (3*a₀*H₀))
        (exposurePrice b L V η ζ (3*a₀*H₀ * initialPrice ε (‖readB‖ * C₀ + C₀) G) (3*a₀*H₀)) t := by
  have r₀ := Real.one_le_sqrt.mpr p
  have u := one_pos.trans_le r₀
  have l₀ := one_pos.trans_le l
  have e := div_le_self p₀.le r₀
  have q := div_pos p₀ u
  have n := physical_window (L:=0) k i l₀ q (by simpa using q.le)
    ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 10)).trans_lt small)
  have m := shell_area k l₀ q s.compact s.strips
    ((mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 6)).trans thin) D

  have a₁ := launch_price h bd obs.regular n a (m.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3)) s.positive.le) (sq_nonneg _)))
  refine estimated h f s.cover obs g cert v₀ j l p eq n ?_ a₁ ?_
  · exact le_of_eq (by rw [mul_div_cancel₀ _ l₀.ne',mul_div_cancel₀ _ u.ne'])
  exact m.trans_eq (by field_simp)

end Rapid
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
