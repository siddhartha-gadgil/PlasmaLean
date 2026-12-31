/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumClip

/-! # Choosing a scattering split before the pulse selection -/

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


theorem Saturated.allocate (h : Saturated d₀ U η) (u : 0 ≤ U) (p : 0 < η)
    (i : 0 < t) (x : 2*U ≤ R*t) (e : A ∈ limitSet d₀) :
    ∃ a ∈ Icc (0:ℝ) R, ∀ α : Fin 6 → ℝ, intensity α = R → α 0 = a →
      ‖Relaxation.profile d₀.profile.data (α 0*t) (α 2*t) - A‖ ≤ 3*η := by
  obtain ⟨s,q,r,l,f,k⟩ := h.inner u p x e
  refine ⟨s/t,⟨div_nonneg q i.le,(div_le_iff₀ i).mpr ((le_add_of_nonneg_right l).trans f.le)⟩,?_⟩
  intro α m y
  have g : α 0*t = s := by rw [y,div_mul_cancel₀ _ i.ne']
  have w : α 2*t = r := by
    apply add_left_cancel (a:=α 0*t)
    rw [← add_mul,show α 0+α 2 = R from m,g,f]
  rwa [g,w]

/-- On the same matched launch, both inclusions are uniform. In the
reverse inclusion only the two active strengths are prescribed and
every measured selection with those strengths realizes the error bound. -/
structure MaxwellRange (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (R t η : ℝ) : Prop where
  upper : ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → intensity α = R →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∃ A ∈ limitSet d₀, ‖Relaxation.velocity d t - A‖ ≤ η
  lower : ∀ A ∈ limitSet d₀, ∃ a ∈ Icc (0:ℝ) R,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → intensity α = R → α 0 = a →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ‖Relaxation.velocity d t - A‖ ≤ η

theorem maxwell_range (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < η) :
    ∃ U ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ R : ℝ, U ≤ R*t → MaxwellRange d₀ R t η := by
  have y : 0 < η/4 := by positivity
  obtain ⟨U,u,k⟩ := saturated d₀ y
  obtain ⟨N,n,σ,s,g⟩ := relative_profile d₀ y
  refine ⟨max N (2*U),le_trans (by linarith : 1 ≤ 2*U) (le_max_right ..),σ,s,?_⟩
  intro t i R m
  obtain ⟨l,h⟩ := max_le_iff.mp m
  have z : 0 < R := pos_of_mul_pos_left (n.trans_le l) i.1.le
  have r := l.trans (mul_le_of_le_one_right z.le (i.2.trans s.2))
  have w {α : Fin 6 → ℝ} (a : ∀ j, 0 ≤ α j) (q : intensity α = R)
      {d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)} (b : Measurement d) :
      ‖Relaxation.velocity d t -
        Relaxation.profile d₀.profile.data (α 0*t) (α 2*t)‖ ≤ η/4 :=
    (g α a (r.trans q.ge) d b t i).trans (mul_le_of_le_one_right y.le (min_le_left ..))
  constructor
  · intro α a q d b
    obtain ⟨V,e,o⟩ := k.outer (mul_nonneg (a 0) i.1.le) (mul_nonneg (a 2) i.1.le)
      (by rw [← add_mul,show α 0+α 2 = R from q]; exact h)
    exact ⟨V,e,(norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (w a q b) o).trans (by linarith))⟩
  intro A e
  obtain ⟨a,v,f⟩ := k.allocate (zero_le_one.trans u) y i.1 h e
  refine ⟨a,v,?_⟩
  intro α p q m d b
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (w p q b) (f α q m)).trans (by linarith))

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
