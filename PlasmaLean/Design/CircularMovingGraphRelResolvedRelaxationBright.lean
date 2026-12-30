/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationVisible

/-! # Strict increase upon adding an observed parallel current -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}

def Bright (V : MaxwellGroup.State) (P : MaxwellGroup.State →L[ℝ] H)
    (A : MaxwellGroup.State) : Prop :=
  Along V A ∧ 0 < ⟪P V,P A⟫

theorem Visible.bright (h : Visible V P) (f : Forward V A) : Bright V P A :=
  ⟨f.along,h.strict f⟩

theorem Visible.pair_self (h : Visible V P) (b : Along V A) : 0 ≤ ⟪P V,P A⟫ :=
  h.pair (Eventually.of_forall fun _ => ⟨1,zero_le_one,(one_smul ℝ _).symm⟩) b

theorem Bright.add (a : Bright V P A) (h : Visible V P) (b : Along V B) :
    Bright V P (A+B) := by
  refine ⟨a.1.add b,?_⟩
  rw [map_add,inner_add_right]
  exact add_pos_of_pos_of_nonneg a.2 (h.pair_self b)

theorem Bright.smul (a : Bright V P A) (p : 0 < s) :
    Bright V P (s • A) := by
  refine ⟨a.1.smul p.le,?_⟩
  rw [map_smul,real_inner_smul_right]
  exact mul_pos p a.2

theorem Bright.nonzero (a : Bright V P A) : P A ≠ 0 := by
  intro e
  have k := a.2
  rw [e,inner_zero_right] at k
  exact lt_irrefl _ k

theorem Visible.norm_le (h : Visible V P) (a : Along V A) (b : Along V (B-A)) :
    ‖P A‖ ≤ ‖P B‖ := by
  have k := norm_add_sq_real (P A) (P (B-A))
  rw [← map_add,add_sub_cancel] at k
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [k,h.pair a b,sq_nonneg ‖P (B-A)‖]

theorem Visible.norm_lt (h : Visible V P) (a : Along V A) (b : Bright V P (B-A)) :
    ‖P A‖ < ‖P B‖ := by
  have k := norm_add_sq_real (P A) (P (B-A))
  rw [← map_add,add_sub_cancel] at k
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [k,h.pair a b.1,pow_pos (norm_pos_iff.mpr b.nonzero) 2]

theorem bright_average (i : IntervalIntegrable I volume 0 1)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, Bright V P (I x)) :
    Bright V P (∫ x in (0:ℝ)..1, I x) := by
  refine ⟨along_average i (fun x e => (h x e).1),?_⟩
  let g := (innerSL ℝ (P V)).comp P
  change 0 < g _
  rw [← g.intervalIntegral_comp_comm i,intervalIntegral.integral_of_le zero_le_one]
  let m := volume.restrict (Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure m := ⟨by simp [m,Real.volume_Ioc]⟩
  have p : ∀ᵐ x ∂m, 0 < g (I x) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x e => (h x e).2
  have q : 0 ≤ᵐ[m] fun x => g (I x) := p.mono fun _ k => k.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae q) ?_
  intro e
  have n := (integral_eq_zero_iff_of_nonneg_ae q (g.integrable_comp i.1)).mp e.symm
  obtain ⟨x,a,b⟩ := (p.and n).exists
  exact a.ne' b

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
