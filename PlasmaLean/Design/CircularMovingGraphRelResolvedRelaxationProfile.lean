/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationPropagation

/-! # Uniform crossover from the initial quadratic field to a linear field -/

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

/-- Full self-field change per unit time. The applied winding is fixed. -/
def velocity (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :=
  let A := field v d.width d.length
  t⁻¹ • (forced A (fun s => -d.evolution.J s) t - A)

theorem velocity_eq (d : BalancedPulse b W S w Λ L F hi rate) (p : 0 ≤ t) :
    velocity d t = t⁻¹ • forced 0 (fun s => -d.evolution.J s - -current₀ d) t := by
  have i := d.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d p,sub_self] at a
  exact congrArg (t⁻¹ • ·) a

/-- A single approximation for arbitrary rates, including the transition
and saturation regimes. The additive Ct term controls the regular dynamics.
The second error comes only from propagation of the angular currents. -/
theorem uniform_profile (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ C > (0:ℝ), ∀ δ > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖velocity d t - profile d₀.profile.data (α 0*t) (α 2*t)‖ ≤
        C*t + δ * min 1 ((α 0+α 2)*t) := by
  obtain ⟨σ,h,K,p,k⟩ := current_uniform d₀
  refine ⟨K,p,?_⟩
  intro δ i
  obtain ⟨a,q,g⟩ := free_deficit d₀.profile.data i
  refine ⟨min σ a,⟨lt_min h.1 q,(min_le_left ..).trans h.2⟩,?_⟩
  intro α hp d r t ht
  rw [velocity_eq d ht.1.le,profile_scaled d₀.profile.data ht.1 hp]
  refine propagated_error ht.1
    (d.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)
    ((interval d₀.profile.data 0 (hp 0) ht.1.le).add
      (interval d₀.profile.data 2 (hp 2) ht.1.le)) ?_
  have j : Ioc (0:ℝ) t ⊆ Ioc 0 σ := Ioc_subset_Ioc_right (ht.2.trans (min_le_left ..))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset j (k α hp d r)] with s hs y
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (free (t-s) (deficit d₀.profile.data α s)) _).trans
    (add_le_add ?_ (g α hp t (Ioc_subset_Ioc_right (min_le_right ..) ht) s hs))
  rw [← map_sub,(free _).norm_map,deficit,response_pair d₀.profile.data hp hs.1.le]
  have v := mul_le_mul_of_nonneg_left y (norm_nonneg s)
  rw [← norm_smul,smul_sub,smul_inv_smul₀ hs.1.ne',
    Real.norm_of_nonneg hs.1.le] at v
  rw [← neg_sub',neg_smul,← neg_sub',norm_neg]
  exact v.trans (by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left hs.2 p.le)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
