/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumTerms

/-! # Uniform initial-time estimates for regular tests -/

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

structure Common (r : Measurement dc) (r' : Measurement dd) (σ K : ℝ) (i : Fin 6) (R : ℝ) :
    Prop where
  pos : ∀ j, 0 ≤ α j
  pos' : ∀ j, 0 ≤ β' j
  zero : α 2 = 0
  zero' : β' 2 = 0
  eq : α i = β' i
  cap : |α i| ≤ R
  live : σ ∈ Ioc (0:ℝ) 1
  good : ∀ᵐ t ∂volume.restrict (Ioc 0 σ), Good r K t
  good' : ∀ᵐ t ∂volume.restrict (Ioc 0 σ), Good r' K t

theorem Image.prefix (e : Image h g) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) (c : Cold d₀ a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h)
    (cg : Continuous g) (kg : HasCompactSupport g)
    (σ K : ℝ) (i : Fin 6) (R : ℝ) (pR : 0 ≤ R) :
    ∃ B ≥ (0:ℝ), ∀ {α β' : Fin 6 → ℝ}
      {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
      {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
      {r : Measurement dc} {r' : Measurement dd}, Common r r' σ K i R → ∀ t ∈ Ioc (0:ℝ) σ,
      ‖Relaxation.moment i a h r.cells t - Relaxation.moment i a h r'.cells t‖ ≤ B*t^2 := by
  obtain ⟨B,j,l⟩ := e.terms d₀ r₀ ca ka c ch kh cg kg K i R pR
  refine ⟨B,j,?_⟩
  intro α β' dc dd r r' u t ht
  obtain ⟨k,f⟩ := weak r u.pos i ca ka ch kh
  obtain ⟨k',f'⟩ := weak r' u.pos' i ca ka ch kh
  have h₀ : dc.profile.data.total = dd.profile.data.total :=
    Lp.ext <| (dc.profile.data.law.and dd.profile.data.law).mono fun _ p => p.1.trans p.2.symm
  have z : t ∈ Icc (0:ℝ) 10 := ⟨ht.1.le,ht.2.trans (u.live.2.trans (by norm_num))⟩
  have s : Ioc (0:ℝ) t ⊆ Ioc 0 10 := Ioc_subset_Ioc_right z.2
  have w : Ioc (0:ℝ) t ⊆ Ioc 0 σ := Ioc_subset_Ioc_right ht.2
  rw [f t z, f' t z,h₀,add_sub_add_left_eq_sub,← integral_sub (k.mono_set s) (k'.mono_set s)]
  refine (norm_integral_le_of_norm_le (integrableOn_const (C:=B*t)
    measure_Ioc_lt_top.ne) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset w u.good,ae_restrict_of_ae_restrict_of_subset w u.good']
      with y hy p q
    exact (l p q u.eq u.zero u.zero' u.cap).trans (mul_le_mul_of_nonneg_left hy.2 j)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht.1.le,sub_zero]
  ring

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
