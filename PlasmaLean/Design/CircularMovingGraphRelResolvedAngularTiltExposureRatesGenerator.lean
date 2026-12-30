/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesGeneratorScaled

/-! # Uniform generator norm of a compact annular approximation -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable {X : ℝ → Species.Phase → ℝ} {y T η : ℝ}

theorem generator_cap (h : Profile X) (i : Fin 6) {ρ : ℝ} (p : 0 < ρ) (R T : ℝ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ closedBall (0:Space) R,
      ∀ q : Space, ‖q‖ ∈ Icc ρ R → |generator 1 (X s) (x,i,q)| ≤ C := by
  let f (z : ℝ × Space) (q : Space) := X z.1 (z.2,i,q)
  have c : ContDiff ℝ 2 (Function.uncurry f) :=
    ((h.smooth i).comp (show ContDiff ℝ ∞ (fun z : (ℝ × Space) × Space =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).of_le (by simp)
  obtain ⟨u,j,k⟩ := Mixed.cap f
    ((isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_closedBall (0:Space) R)) p R c
  refine ⟨u,j,?_⟩
  intro s w x a q m
  change |1 / ‖q‖^3 * Bath.AngleTest.lap (f (s,x)) q| ≤ u
  rw [one_div,inv_mul_eq_div]
  exact k (s,x) ⟨w,a⟩ q m

theorem generator_bounded (h : Profile X) (T : ℝ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, Angular.Bound (generator 1 (X s)) C := by
  obtain ⟨R,_,r,k,o⟩ := h.support
  let G := (Angular.cylinder R R).indicator (fun _ => (1:ℝ))
  have c := cylinder_compact R R
  have m : MemLp G 2 Species.ν :=
    memLp_indicator_const _ c.measurableSet.nullMeasurableSet _ (Or.inr c.measure_lt_top.ne)
  choose b p g using (fun i => generator_cap h i k R T)
  obtain ⟨i,_,l⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have a := (self_bound m).smul (b i)
  refine ⟨|b i| * (Angular.size G + 1),mul_pos (abs_pos.mpr (p i).ne')
    (add_pos_of_nonneg_of_pos (size_nonneg _) zero_lt_one),?_⟩
  intro s w
  have one : ∀ i : Fin 6, 0 ≤ (1 : Fin 6 → ℝ) i := fun _ => zero_le_one
  have y := (generator_meas h one s).aestronglyMeasurable (μ:=Species.ν)
  have z (z : Species.Phase) : ‖generator 1 (X s) z‖ ≤ ‖(b i • G) z‖ := by
    by_cases n : ‖z.1‖ ≤ R ∧ ‖z.2.2‖ ∈ Icc r R
    · have x := mem_closedBall_zero_iff.mpr n.1
      have q : z ∈ Angular.cylinder R R :=
        ⟨x,trivial,mem_closedBall_zero_iff.mpr n.2.2⟩
      rw [Pi.smul_apply,show G z = 1 from indicator_of_mem q _,smul_eq_mul,mul_one,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (p i)]
      exact (g z.2.1 s w z.1 x z.2.2 n.2).trans (l _ (Finset.mem_univ _))
    have j (p : Space) (l : ‖p‖ = ‖z.2.2‖) : X s (z.1,z.2.1,p) = 0 := by
      by_contra e
      have i := o s (z.1,z.2.1,p) e
      exact n ⟨i.1,l ▸ i.2⟩
    rw [generator_off h one s j,norm_zero]
    exact norm_nonneg _
  refine ⟨a.mem.mono y (Eventually.of_forall z), (ENNReal.toReal_mono a.mem.eLpNorm_lt_top.ne
    (eLpNorm_mono y z)).trans (a.le.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
