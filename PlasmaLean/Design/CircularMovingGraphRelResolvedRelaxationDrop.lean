/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationStep

/-! # A common lower bound on fixed drops of all electric energy curves -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

def Drop (P : MaxwellGroup.State →L[ℝ] H) (x y k j B : ℝ) : Prop :=
  ∀ s ∈ Icc k (B+k), curve l P x y (s+k) + j ≤ curve l P x y s

theorem uniform_drop (h : Polarized d m C) (o : 0 < δ) (g : 0 < k) {B : ℝ} (a : 0 ≤ B) :
    ∃ j > (0:ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y = 1 →
      Drop d.profile.data project x y k j B ∧
      ∀ D : Set Space, rim v w Λ δ ⊆ D → ∀ e : Space, ‖e‖ = 1 →
        Drop d.profile.data (Sensor.probe D e) x y k j B := by
  obtain ⟨j,i,z⟩ := step_lower d h o g a
  refine ⟨_,energyRate_pos i,?_⟩
  intro x y p q r
  have w : x ∈ Icc (0:ℝ) 1 := ⟨p,by linarith⟩
  constructor
  · intro s b
    apply step_energy d (launch_visible d) g i p q r (g.trans_le b.1)
    have l := z x w s b _ Subset.rfl _ (Layer.unit_axis 0)
    rw [← probe_project] at l
    exact l.trans (contraction (probe_cap _ (Layer.unit_axis 0)) _)
  intro D sub e n s b
  exact step_energy d (all_visible h o sub n) g i p q r (g.trans_le b.1) (z x w s b D sub e n)

variable {B : ℝ}

theorem drop_before (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (w : x₁+x₂ = 1)
    (r : Drop d.profile.data P x₁ x₂ k j B) (g : 0 < k) (b : z ≤ B)
    (u : 0 < s) (t : s ≤ z-2*k) :
    curve d.profile.data P x₁ x₂ z + j ≤ curve d.profile.data P x₁ x₂ s := by
  have a := r (z-k) ⟨by linarith,by linarith⟩
  rw [sub_add_cancel] at a
  exact a.trans ((curve_strict d h p q (by rw [w];exact zero_lt_one)) u
    (show 0 < z-k by linarith) (by linarith)).le

theorem drop_after (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (w : x₁+x₂ = 1)
    (r : Drop d.profile.data P x₁ x₂ k j B) (g : 0 < k) (b : z ≤ B)
    (u : 0 < z) (t : z+2*k < s) :
    curve d.profile.data P x₁ x₂ s + j ≤ curve d.profile.data P x₁ x₂ z := by
  have l := curve_strict d h p q (by rw [w];exact zero_lt_one)
  have i := add_pos u g
  exact (add_le_add_left (l (add_pos i g) (show 0 < s by linarith) (by linarith)).le _).trans
    ((r (z+k) ⟨by linarith,by linarith⟩).trans (l u i (by linarith)).le)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
