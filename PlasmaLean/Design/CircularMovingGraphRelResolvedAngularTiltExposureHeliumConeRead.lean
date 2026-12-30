/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumDetect

/-! # Excluding vanishing of the directional helium current on a patch -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

/-- The sign can change across the patch. It suffices that at each point
one of the two orientations has the strict low-band response. -/
def SignOn (d : BalancedPulse b W S w Λ L F hi rate) (A : Set Space) (E : Space) : Prop :=
  ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ U ⊆ A ∧
    ∀ᵐ z ∂volume.restrict U, Sign (fun p => source d 0 (z,4,p)) E ∨
      Sign (fun p => source d 0 (z,4,p)) (-E)

theorem projected (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < ε) (A : Set Space) (E : Space) (h : SignOn d A E)
    (F : ℕ → ℝ → ℝ) (m : ∀ n, Measurable (F n))
    (b₀ : ∀ n, ∃ C : ℝ, ∀ x, ‖F n x‖ ≤ C)
    (c : ℝ) (q : 0 < c) (l : ∀ n, ∀ x, c * lowBand x ≤ F n x)
    (g : ∀ n, ∀ x, 2000 ≤ x → F n x = 0) :
    ¬ Tendsto (fun n => Sensor.probe A E (read (chargeUnit ε) L
      (fun y => if y.1 = 4 then F n (kinetic y.2) else 0) (source d 0))) atTop (𝓝 0) := by
  intro u
  choose C k using b₀
  let H (n : ℕ) := read (chargeUnit ε) L (detector (F n)) (source d 0)
  let V (n : ℕ) := Sensor.probe A E (H n)
  change Tendsto V atTop (𝓝 0) at u
  obtain ⟨φ,_,a⟩ := (tendstoInMeasure_of_tendsto_Lp u).exists_seq_tendsto_ae
  have transfer : ∀ᵐ z : Space, ∀ n : ℕ, ∀ j : Space,
      Sensor.direction j (H n z) =
        2*chargeUnit ε * reading (fun p => source d 0 (z,4,p)) j (F n) :=
    ae_all_iff.mpr (fun n => read_direction d (m n) (k n))
  have localize : ∀ᵐ z ∂volume.restrict A, ∀ n : ℕ, V n z = ⟪E,readE (H n z)⟫ :=
    ae_all_iff.mpr (fun n => Sensor.probe_ae A E (H n))
  obtain ⟨U,o,y,b,v⟩ := h
  have : (ae (volume.restrict U)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (o.measure_pos volume y).ne')
  have i := ae_restrict_of_ae_restrict_of_subset b
    (a.and (localize.and (Lp.coeFn_zero ℝ 2 (volume.restrict A))))
  obtain ⟨z,sg,⟨t,e,k₀⟩,w,i⟩ := (v.and
    (i.and ((ae_restrict_of_ae transfer).and (ae_restrict_of_ae (integral_birth d))))).exists
  let G := fun p => source d 0 (z,4,p)
  have a₀ : Tendsto (fun n => ⟪E,readE (H (φ n) z)⟫) atTop (𝓝 0) := by
    rw [k₀] at t
    exact t.congr' (Eventually.of_forall fun n => e (φ n))
  have finish (j : Space) (s : Sign G j)
      (t₀ : Tendsto (fun n => Sensor.direction j (H (φ n) z)) atTop (𝓝 0)) : False := by
    have pos : 0 < 2 * chargeUnit ε := mul_pos (by norm_num) (charge_pos p)
    have l₀ : 0 ≤ 2*chargeUnit ε * (c * reading G j lowBand) := by
      apply le_of_tendsto t₀
      filter_upwards with n
      rw [w _ j]
      exact mul_le_mul_of_nonneg_left
        (s.compare i c q (m _) (k _) (l _) (g _)) pos.le
    exact (mul_neg_of_pos_of_neg pos (mul_neg_of_pos_of_neg q s.strict)).not_ge l₀
  rcases sg with s|s
  · exact finish E s a₀
  apply finish (-E) s
  change Tendsto (fun n => ⟪-E,readE (H (φ n) z)⟫) atTop (𝓝 0)
  simpa only [inner_neg_left,neg_zero] using a₀.neg

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
