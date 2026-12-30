/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSmall

/-! # Matching signed integrated fluxes under changes in the other species -/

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
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

def totalFlux (r : Measurement d) (i : Fin 6) (a : Space → ℝ) (E : Space) (t : ℝ) :=
  ∫ s in Ioc 0 t, flux r i a E s

theorem flux_match (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a)
    (σ K : ℝ) (i : Fin 6) (R : ℝ) (pR : 0 ≤ R) (E : Space) {η : ℝ} (p : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ {α β' : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
      {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
      {r : Measurement dc} {r' : Measurement dd}, Common r r' σ K i R →
      ‖totalFlux r i a E t - totalFlux r' i a E t‖ ≤ η*t^2 := by
  have pn : 0 < η/2 := half_pos p
  obtain ⟨B,q,y⟩ := flux_error d₀ r₀ ca ka c σ K i R pR E pn
  by_cases j : 0 < σ
  · have n : 0 < η/2 / (B+1) := by positivity
    filter_upwards [Ioc_mem_nhdsGT j,Ioc_mem_nhdsGT n] with t ht k
    intro α β' d d' r r' u
    have w : Ioc (0:ℝ) t ⊆ Ioc 0 σ := Ioc_subset_Ioc_right ht.2
    have m : Ioc (0:ℝ) t ⊆ Icc 0 10 := Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right (ht.2.trans (u.live.2.trans (by norm_num))))
    have a₁ : IntegrableOn (flux r i a E) (Ioc 0 t) := ((flux_cont r u.pos i E ca ka).integrableOn_compact isCompact_Icc).mono_set m
    have a₂ : IntegrableOn (flux r' i a E) (Ioc 0 t) := ((flux_cont r' u.pos' i E ca ka).integrableOn_compact isCompact_Icc).mono_set m
    rw [totalFlux,totalFlux,← integral_sub a₁ a₂]
    refine (norm_integral_le_of_norm_le (integrableOn_const (C:=η*t)
      measure_Ioc_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset w
        (y u)] with s hs l
      have b₁ : B*s ≤ η/2 := by
        have a := (le_div_iff₀ (by positivity : 0 < B+1)).mp (hs.2.trans k.2)
        linarith [hs.1]
      have a := mul_le_mul_of_nonneg_right b₁ hs.1.le
      exact l.trans (by nlinarith [mul_le_mul_of_nonneg_left hs.2 p.le])
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1.le,sub_zero]
    ring
  exact Eventually.of_forall fun _ _ _ _ _ _ _ u => False.elim (j u.live.1)

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
