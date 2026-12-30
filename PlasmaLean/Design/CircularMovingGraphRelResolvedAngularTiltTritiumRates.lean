/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSlice

/-! # Small-time comparison of individual species with matching rates -/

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

def remainder (r : Measurement dc) (t : ℝ) :=
  defect x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t (realized r 0 t)

structure Good (r : Measurement dc) (K t : ℝ) : Prop where
  live : t ∈ Ioc (0:ℝ) 10
  bound : Angular.Bound (remainder r t) K
  mem : MemLp (realized r 0 t) 2 Species.ν
  exact : ∀ᵐ z, ∀ᵐ m ∂Species.μ, realized r 0 t (z,m) = r.cells t z m

theorem good_times (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ j, 0 ≤ α j) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ᵐ t ∂volume.restrict (Ioc 0 σ), Good r K t := by
  obtain ⟨σ,j,K,p,f⟩ := phase_uniform d₀
  have s : Ioc (0:ℝ) σ ⊆ Ioc 0 10 := Ioc_subset_Ioc_right (j.2.trans (by norm_num))
  refine ⟨σ,j,K,p,?_⟩
  intro α h d r
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset s
    (realized_rep r 0)] with t ht k
  exact ⟨s ht,f _ h d r t ht,k.1,k.2⟩

theorem Good.time (g : Good r K t) : t ∈ Icc (0:ℝ) 10 := ⟨g.live.1.le,g.live.2⟩

theorem Good.component (g : Good r K t) (i : Fin 6) :
    ∀ᵐ z, ∀ᵐ p, r.cells t z (i,p) =
      Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i a => α i/a^3)
        t (z,i,p) + t * remainder r t (z,i,p) := by
  filter_upwards [g.exact] with z h
  filter_upwards [species_ae h i] with p l
  rw [← l,remainder,defect,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    ← mul_assoc,mul_inv_cancel₀ g.live.1.ne',one_mul,add_sub_cancel]

theorem Good.difference (g : Good r K t) (g' : Good r' K t) (q : α i = β' i) :
    ∀ᵐ z, ∀ᵐ p, r.cells t z (i,p) - r'.cells t z (i,p) =
      t * (remainder r t - remainder r' t) (z,i,p) := by
  filter_upwards [g.component i,g'.component i] with z h j
  filter_upwards [h,j] with p a b
  rw [a,b,angular_formula,angular_formula,q,Pi.sub_apply,mul_sub,add_sub_add_left_eq_sub]

theorem Good.electron (g : Good r K t) (q : α 2 = 0) :
    ∀ᵐ z, ∀ᵐ p, r.cells t z (2,p) =
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,2,p) + t * remainder r t (z,2,p) := by
  filter_upwards [g.component 2] with z h
  filter_upwards [h] with p a
  rw [a,← angular_zero _ _ _ (fun i v => α i/v^3),angular_formula,angular_formula,q]
  simp

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
