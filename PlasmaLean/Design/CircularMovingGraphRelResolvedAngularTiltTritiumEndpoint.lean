/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumOdd

/-! # Uniform linear growth of the cubic dipole at launch -/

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


namespace Tritium
open _root_.PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

theorem closed_prefix {f g : ℝ → ℝ} (p : σ ∈ Ioc (0:ℝ) 1)
    (c : ContinuousOn f (Icc 0 10)) (l : Continuous g)
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 σ), f t ≤ g t) :
    ∀ t ∈ Icc (0:ℝ) σ, f t ≤ g t := by
  have i : Icc (0:ℝ) σ ⊆ Icc 0 10 := Icc_subset_Icc_right (p.2.trans (by norm_num))
  have j : Ioo (0:ℝ) σ ⊆ Icc 0 10 := Ioo_subset_Icc_self.trans i
  have f₀ := ContinuousOn.le_of_ae_le isOpen_Ioo (c.mono j) l.continuousOn
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self e)
  intro t ht
  exact ContinuousWithinAt.closure_le (by rwa [closure_Ioo p.1.ne])
    ((c t (i ht)).mono j) l.continuousWithinAt f₀

theorem odd_cube (L : ℝ) (E p : Space) : cube L 1 E (-p) = -cube L 1 E p := by
  have e : Average.V (masses 1) (-p) = -Average.V (masses 1) p := by
    simp [Average.V,Rel.Collision.H]
  simp only [cube,velocity,norm_neg,e,inner_neg_left,mul_neg]

theorem cube_linear (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (E : Space) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ B ≥ (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Icc (0:ℝ) σ, ‖Relaxation.moment 1 a (cube L 1 E) r.cells t‖ ≤ B*t := by
  obtain ⟨σ,p,K,_,h⟩ := good_times d₀
  obtain ⟨C,k,l⟩ := probes ca ka
  have c := cube_smooth L 1 E
  have q := cube_compact L 1 E
  obtain ⟨R,y,v,_⟩ := twice_probes c q
  obtain ⟨R₁,_,u⟩ := radius q
  refine ⟨σ,p,C*R*budgetPrice (tsupport a) K R₁ 0,
    mul_nonneg (mul_nonneg k y) (budget_nonneg ..),?_⟩
  intro α m d r
  refine closed_prefix p (moment_cont r m 1 ca ka c q).norm
    (continuous_const.mul continuous_id') ?_
  filter_upwards [h α m d r] with t g
  exact g.odd m (odd_cube L E) ka c.continuous q k y l.value v R₁ u

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
