/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEven

/-! # First derivative of the tritium dipole for any fixed rates -/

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

theorem screen_sub (i : Fin 6) (f g : Species.Phase → ℝ) :
    screen i (f-g) = screen i f - screen i g := by
  ext z
  by_cases h : z.2.1 = i <;> simp [screen,h]

theorem screen_smul (i : Fin 6) (u : ℝ) (f : Species.Phase → ℝ) :
    screen i (u • f) = u • screen i f := by
  ext z
  by_cases h : z.2.1 = i <;> simp [screen,h]

theorem current_sub {f h : Species.Phase → ℝ} (m : MemLp f 2 Species.ν)
    (n : MemLp h 2 Species.ν) (q L : ℝ) :
    toCurrent q L (f-h) = toCurrent q L f - toCurrent q L h := by
  rw [subtract q L m n,add_sub_cancel_left]

theorem isolated_congr (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)) (i : Fin 6) :
    isolated d₀ i = isolated d' i := by
  apply Lp.ext
  filter_upwards [toCurrent_eq (chargeUnit ε) L (screen_mem i (regularSlope_mem d₀)),
    toCurrent_eq (chargeUnit ε) L (screen_mem i (regularSlope_mem d')),
    Measure.ae_ae_of_ae_prod (regular_congr d₀ d')] with z a b u
  unfold isolated
  rw [a,b]
  apply integral_congr_ae
  filter_upwards [u] with p hp
  by_cases h : p.1 = i <;> simp [screen,h,hp]

theorem screened_limit {f : ℝ → Species.Phase → ℝ}
    (s : Tendsto (fun t => eLpNorm (f t) 2 Species.ν) (𝓝[>] 0) (𝓝 0))
    (q L : ℝ) (i : Fin 6) :
    Tendsto (fun t => toCurrent q L (screen i (f t))) (𝓝[>] 0) (𝓝 0) := by
  apply moment_vanishes
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s
    (fun _ => bot_le) (fun t => eLpNorm_indicator_le (p:=2) (μ:=Species.ν)
      (f t) (screen_meas i).nullMeasurableSet)

theorem fixed_slope (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i) (ha : MemLp a 2 volume) (E : Space) :
    ∃ Q : ℝ → ℝ,
      Tendsto Q (𝓝[>] 0) (𝓝 (reader a E (isolated d₀ 1))) ∧
      ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
        charges (chargeUnit ε) 1 * flux r 1 a E t = t * Q t := by
  let Y := J.state w Λ (S (w/Λ))
  let H := regularSlope dc
  let f := realized r H
  let G := quotient x (chargeUnit ε) Y α f
  obtain ⟨m,j,h⟩ := matched_phase r p
  have v := screened_limit (f:=fun t => G t-H) h (chargeUnit ε) L 1
  rw [isolated_congr d₀ dc]
  let Q := fun t => reader a E (isolated dc 1 +
    toCurrent (chargeUnit ε) L (screen 1 (G t - H)))
  refine ⟨Q,?_,?_⟩
  · have z := ((reader a E).continuous.tendsto _).comp (v.const_add (isolated dc 1))
    simpa only [Q,Function.comp_def,add_zero] using z
  filter_upwards [j,ae_restrict_mem measurableSet_Ioc,flux_read r H ha 1 E] with t k u e
  have n : MemLp (G t) 2 Species.ν := defect_mem dc.profile.data p u.1.le k.1
  have a₁ := screen_mem 1 (angular_test dc.profile.data p u.1).mem
  have a₂ := screen_mem 1 k.1
  unfold Q isolated
  rw [← e,screen_sub,current_sub (screen_mem 1 n) (screen_mem 1 m),add_sub_cancel]
  unfold G quotient defect
  rw [screen_smul,screen_sub,current_smul (a₂.sub a₁),current_sub a₂ a₁,map_smul,map_sub,
    orbit_read dc ha p u.1,sub_zero,smul_eq_mul,mul_inv_cancel_left₀ u.1.ne']

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
