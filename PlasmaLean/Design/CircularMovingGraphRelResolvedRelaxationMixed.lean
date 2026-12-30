/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationIncrease

/-! # Mixed limits with only one dipole fully relaxed -/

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

def Pair (i j : Fin 6) : Prop := (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {j : Fin 6}

theorem mixed_strict (h : Visible (current₀ d) P) (r : Pair i j) (q : 0 ≤ s) :
    ‖P (share d.profile.data i + average d.profile.data j s)‖ ∈ Ioo 0 ‖P (current₀ d)‖ := by
  have a : i = 0 ∨ i = 2 := r.imp And.left And.left
  have b : j = 0 ∨ j = 2 := (Or.symm r).imp And.right And.right
  have g := (h.bright (share_forward d a)).add h (average_along d b q)
  refine ⟨norm_pos_iff.mpr g.nonzero,h.norm_lt g.1 ?_⟩
  have y : share d.profile.data i + share d.profile.data j = current₀ d := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact launch_current d
    rw [add_comm]
    exact launch_current d
  have e : current₀ d - (share d.profile.data i + average d.profile.data j s) =
      share d.profile.data j - average d.profile.data j s := by
    rw [← y,add_sub_add_left_eq_sub]
  rw [e]
  exact average_gap d h b q

variable {ι : Type} {u₀ : Filter ι} {t₀ : ι → ℝ} {ξ : ι → Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi rate}
    {d' : ∀ n, BalancedPulse b W S w Λ L F hi (fun i z => ξ n i / z^3)}

theorem mixed_field (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0)) (u : Pair i j) (q : 0 ≤ s)
    (a : Tendsto (fun n => ξ n i*t₀ n) u₀ atTop)
    (g : Tendsto (fun n => ξ n j*t₀ n) u₀ (𝓝 s)) :
    Tendsto (fun n => velocity (d' n) (t₀ n)) u₀
      (𝓝 (share d₀.profile.data i + average d₀.profile.data j s)) := by
  apply profile_limit (d₀:=d₀) p r h
  have m : ∀ᶠ n in u₀, ξ n j * t₀ n ∈ Ici (0:ℝ) :=
    (h.eventually self_mem_nhdsWithin).mono fun n v => mul_nonneg (p n j) (le_of_lt v)
  have l := (average_full d₀.profile.data i).comp a
  have y := (average_cont d₀.profile.data j s q).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨g,m⟩)
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l.add y
  rw [add_comm]
  exact y.add l

theorem mixed_energy (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0)) (u : Pair i j) (q : 0 ≤ s)
    (a : Tendsto (fun n => ξ n i*t₀ n) u₀ atTop)
    (g : Tendsto (fun n => ξ n j*t₀ n) u₀ (𝓝 s)) :
    let U := pressureUnit * SI.light^3 / 2 *
      ‖project (share d₀.profile.data i + average d₀.profile.data j s)‖^2
    U ∈ Ioo 0 (pressureUnit * SI.light^3 / 2 * ‖current₀ d₀‖^2) ∧
    Tendsto (fun n => electricJoules (d' n) (t₀ n) / (t₀ n)^2) u₀ (𝓝 U) := by
  obtain ⟨y,k⟩ := mixed_strict d₀ (launch_visible d₀) u q
  rw [launch_electric] at k
  exact ⟨⟨mul_pos unit_pos (pow_pos y _),
    mul_lt_mul_of_pos_left ((sq_lt_sq₀ y.le (norm_nonneg _)).mpr k) unit_pos⟩,
    energy_limit (mixed_field d₀ p r h u q a g)⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
