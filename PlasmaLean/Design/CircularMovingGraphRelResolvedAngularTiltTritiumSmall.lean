/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumCut

/-! # Rates with a common component have matching flux to first order -/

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

theorem Good.tensor (s : Good r K t) (i : Fin 6)
    (ca : Continuous a) (ka : HasCompactSupport a) (ch : Continuous h) (kh : HasCompactSupport h) :
    IntegrableOn (fun z => Relaxation.sample i (Tritium.tensor a h z) (r.cells t z))
      (tsupport a) := by
  obtain ⟨X,w⟩ := ka.exists_bound_of_continuous ca
  obtain ⟨Y,k⟩ := kh.exists_bound_of_continuous ch
  exact (tensor_probe ca ch kh X Y ((norm_nonneg _).trans (w 0)) ((norm_nonneg _).trans (k 0))
    w (L:=L) (fun z _ => k z)).integrable s i ka

theorem Good.subtract (s : Good r K t) (i : Fin 6)
    (ca : Continuous a) (ka : HasCompactSupport a) (ch : Continuous h) (kh : HasCompactSupport h)
    (cg : Continuous g) (kg : HasCompactSupport g) :
    Relaxation.moment i a (h-g) r.cells t =
    Relaxation.moment i a h r.cells t - Relaxation.moment i a g r.cells t := by
  rw [tensor_eq ka r,tensor_eq ka r,tensor_eq ka r,score,score,score,
    ← integral_sub (s.tensor i ca ka ch kh) (s.tensor i ca ka cg kg)]
  apply integral_congr_ae
  filter_upwards with z
  rw [Relaxation.sample,Relaxation.sample,Relaxation.sample]
  have j : ∀ {f : Space → ℝ}, HasCompactSupport f → Continuous f →
      Integrable (fun p => r.cells t z (i,p) * Tritium.tensor a f z p) := by
    intro f k d
    have h₁ : HasCompactSupport (Tritium.tensor a f z) := by
      exact HasCompactSupport.intro k.isCompact (fun y hy => by
        rw [Tritium.tensor,image_eq_zero_of_notMem_tsupport hy,mul_zero])
    exact sample_finite _ h₁ (continuous_const.mul d) _ _
  rw [← integral_sub (j kh ch) (j kg cg)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Tritium.tensor,Pi.sub_apply,mul_sub]

theorem flux_error (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a)
    (σ K : ℝ) (i : Fin 6) (R : ℝ) (pR : 0 ≤ R) (E : Space) {η : ℝ} (p : 0 < η) :
    ∃ B ≥ (0:ℝ), ∀ {α β' : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
      {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
      {r : Measurement dc} {r' : Measurement dd}, Common r r' σ K i R → ∀ᵐ t ∂volume.restrict (Ioc 0 σ),
      ‖flux r i a E t - flux r' i a E t‖ ≤ η*t + B*t^2 := by
  obtain ⟨X,l,k⟩ := probes ca ka
  let Y := budgetPrice (tsupport a) (K+K) L 0
  have y : 0 ≤ Y := budget_nonneg ..
  have n : 0 < η / (X*Y+1) := by positivity
  obtain ⟨P,bP⟩ := close_window L i E n
  obtain ⟨g,im,cg,kg⟩ := window_image P i E
  have hc := P.component_smooth 0 (masses_pos i) E
  have hk := P.component_compact 0 (masses i) E
  obtain ⟨B,m,v⟩ := im.prefix d₀ r₀ ca ka c (hc.of_le (by simp)) hk cg kg σ K i R pR
  refine ⟨B,m,?_⟩
  intro α β' d d' r r' u
  filter_upwards [ae_restrict_mem measurableSet_Ioc,u.good,u.good'] with t ht s s'
  have c₀ := (velocity_smooth L i E).continuous
  have k₀ := velocity_compact L i E
  have h₀ := s.moment s' u.eq ca.continuous ka (c₀.sub hc.continuous)
    (k₀.sub hk) l n.le k.value bP
  rw [s.subtract i ca.continuous ka c₀ k₀ hc.continuous hk,
    s'.subtract i ca.continuous ka c₀ k₀ hc.continuous hk,
    velocity_eq,velocity_eq,sub_sub_sub_comm] at h₀
  have j := v u t
  have m' : X * (η / (X*Y+1)) * Y ≤ η := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right m' s.live.1.le)
  exact (norm_le_norm_sub_add ..).trans (add_le_add h₁ (j ht))

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
