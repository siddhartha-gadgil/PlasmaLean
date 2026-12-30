/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularKernel

/-! # Positive scale and nonzero charge wherever the launch carries current -/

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




include l

theorem current_active (z : Space) (h : Y.current z ≠ 0) :
    q ≠ 0 ∧ Y.scale z ≠ 0 := by
  have a := l.prepared z
  have b := LaunchStress.current a
  rw [a.profile] at b
  constructor
  · intro e
    have k : charges q = 0 := by
      ext i
      fin_cases i <;> simp [charges,e]
    apply h
    rw [← b]
    simp [LaunchStress.particleCurrent,k]
  intro e
  have k (p : Species.Momentum) :
      ((calibrated Z).profile q (Y.scale z) (Y.pressure z)
        (Y.current z) (Y.stress z)).val p = 0 := by
    rcases p with ⟨i,p⟩
    fin_cases i <;> simp [Mixture.profile,Mixture.modulate,Densities.val,Layer.density,e]
  apply h
  exact b.symm.trans (by simp only [LaunchStress.particleCurrent,k,zero_smul,integral_zero])


def Opposes (j : Space) (f : MaxwellGroup.Fiber) :=
  ∃ t : ℝ, 0 < t ∧ f = -(t • electricMap j)

theorem dipoles_oppose (z : Space) (n : 0 ≤ Y.scale z) :
    Opposes (Y.current z) (dipoleSlope Z q Y (unitRate 0) z) ∧
    Opposes (Y.current z) (dipoleSlope Z q Y (unitRate 2) z) := by
  by_cases h : Y.current z = 0
  · constructor
    · refine ⟨1,one_pos,?_⟩
      rw [(rate_slice l 0 z).2]
      simp [rateKernel,dipole_D,Moments.deuteron,h]
    refine ⟨1,one_pos,?_⟩
    rw [(rate_slice l 2 z).2]
    simp [rateKernel,dipole_e,Moments.electron,h]
  obtain ⟨a,b⟩ := current_active l z h
  have p := lt_of_le_of_ne n (Ne.symm b)
  let k := (calibrated Z).moments (Y.scale z)
  have g : 0 < (Y.scale z)^5 * k.determinant := mul_pos (pow_pos p _)
    (add_pos (mul_pos k.ae k.rd) (mul_pos k.ad k.re))
  exact ⟨rate_drag l _ z (calibrated Z).D _ _ (deuterium Z)
      (div_pos (mul_pos (by norm_num) k.ae) g) p (masses_pos 0) h (kernel_D a z),
    rate_drag l _ z (calibrated Z).E _ _ (electrons Z)
      (div_pos (mul_pos (by norm_num) k.ad) g) p (masses_pos 2) h (kernel_e a z)⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
