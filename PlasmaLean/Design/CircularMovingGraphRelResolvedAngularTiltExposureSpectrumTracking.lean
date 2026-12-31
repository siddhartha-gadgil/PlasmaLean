/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumClocks

/-! # Stability of inverse times without measured monotonicity -/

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
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {f : ℝ → ℝ} {g b₁ : ℝ}

/-- A single positive root of the model predicts the first and last
visits by the observation within a prescribed multiplicative factor. -/
def Tracked (Y f : ℝ → ℝ) (E σ a : ℝ) : Prop :=
  ∃ t > (0:ℝ), f t = E ∧ (∀ s > (0:ℝ), f s = E → s = t) ∧
    Crossing Y E σ (t/a) (a*t)

def Stable (Y f : ℝ → ℝ) (σ η : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) σ, |Y t - f t| ≤ η*f t

theorem choose_error (h : 1 < g) :
    ∃ η ∈ Ioo (0:ℝ) 1, 1+η ≤ g ∧ 1 < (1-η)*g := by
  have p := zero_lt_one.trans h
  let z := (g-1)/(2*g)
  have u : 0 < z := div_pos (sub_pos.mpr h) (by positivity)
  have m : 2 * z * g = g-1 := by
    rw [mul_comm 2,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have l : z ≤ z*g := le_mul_of_one_le_right u.le h.le
  exact ⟨z,⟨u,(div_lt_one (by positivity : (0:ℝ) < 2*g)).mpr (by linarith)⟩,
    by linarith,by linarith⟩

theorem tracked (a₀ : 1 < a) (i : η ∈ Ioo (0:ℝ) 1)
    (l : 1+η ≤ g) (u : 1 < (1-η)*g) (p : 0 < U) (y : a*U ≤ σ)
    (c : ContinuousOn f (Ici 0)) (z : f 0 = 0) (m : StrictMonoOn f (Ici 0))
    (k : ∀ t ∈ Ioc (0:ℝ) U, g*f t ≤ f (a*t))
    (w : ContinuousOn Y (Ioc 0 σ)) (h : Stable Y f σ η)
    (e : E ∈ Ioc (0:ℝ) (f U)) :
    Tracked Y f E σ a := by
  have b := zero_lt_one.trans a₀
  obtain ⟨t,ht,f₀⟩ := intermediate_value_Icc p.le (c.mono Icc_subset_Ici_self)
    (show E ∈ Icc (f 0) (f U) from ⟨z.le.trans e.1.le,e.2⟩)
  have q : 0 < t := ht.1.lt_of_ne fun r => by
    rw [← r,z] at f₀
    exact e.1.ne f₀
  have r : a*t ≤ σ := (mul_le_mul_of_nonneg_left ht.2 b.le).trans y
  have j : t ≤ a*t := le_mul_of_one_le_left q.le a₀.le
  have x : t/a ≤ t := div_le_self q.le a₀.le
  have late (s : ℝ) (v : s ∈ Icc (a*t) σ) : E < Y s := by
    have n := (abs_le.mp (h s ⟨(mul_pos b q).trans_le v.1,v.2⟩)).1
    calc
      _ < (1-η)*g*E := lt_mul_of_one_lt_left e.1 u
      _ ≤ (1-η)*f s := by
        rw [mul_assoc,← f₀]
        exact mul_le_mul_of_nonneg_left ((k t ⟨q,ht.2⟩).trans
          (m.monotoneOn (mul_pos b q).le ((mul_pos b q).le.trans v.1) v.1)) (sub_pos.mpr i.2).le
      _ ≤ Y s := by linarith only [n]
  refine ⟨t,q,f₀,fun s u w => m.injOn u.le q.le (w.trans f₀.symm),
    crossing w (div_pos q b) (mul_pos b q) r ?_ (late _ ⟨le_rfl,r⟩).le
      (fun s v => late _ ⟨v.1.le,v.2⟩)⟩
  intro s v
  have w := v.2.trans_le x
  have n := (abs_le.mp (h s ⟨v.1,w.le.trans (j.trans r)⟩)).2
  have d := (show 0 ≤ f s from z.ge.trans (m.monotoneOn le_rfl v.1.le v.1.le))
  calc
    _ ≤ (1+η)*f s := by linarith only [n]
    _ ≤ g*f s := mul_le_mul_of_nonneg_right l d
    _ ≤ f (a*s) := k _ ⟨v.1,w.le.trans ht.2⟩
    _ < f t := m (mul_pos b v.1).le q.le ((lt_div_iff₀' b).mp v.2)
    _ = E := f₀

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
