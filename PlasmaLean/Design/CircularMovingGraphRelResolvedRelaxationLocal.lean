/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationSlice

/-! # Each positive spectral weight preserves the electric current direction -/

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

variable {f : ℝ → ℝ}

theorem weighted_transfer (i : Fin 6) (z : Space) (D : Matched.Seed) (a m : ℝ)
    (g : Invariant D.packet.f) (v : ∀ r > 0, 0 < f r)
    (u : 0 < a) (p : 0 < Y.scale z) (r : 0 < m) (b : Y.current z ≠ 0)
    (e : ∀ y, rateKernel Z q Y (unitRate i) z (i,y) =
      -electricMap (drag D a (Y.scale z) m (Y.current z) y))
    (h : Integrable (weightedKernel Z q Y i f z)) :
    ∃ t : ℝ, 0 < t ∧ (∫ y, weightedKernel Z q Y i f z y) =
      t • electricMap (Y.current z) := by
  let w := weighted D a (Y.scale z) m (Y.current z) (restore f)
  have j (y) : weightedKernel Z q Y i f z y = electricMap (w y) := by
    simp only [weightedKernel,e,neg_neg,w,weighted,map_smul]
  have b₁ : Integrable w := by
    refine (Species.readE.integrable_comp h).congr ?_
    filter_upwards with y
    simp only [j]
    change Species.readE (Species.electric (w y)) = _
    ext i
    fin_cases i <;> simp [Species.readE,Species.electric]
  have vv (r : ℝ) (p : 0 < r) : 0 < restore f r :=
    div_pos (mul_pos (v r p) (pow_pos p _)) two_pos
  obtain ⟨t,t₁,t₂⟩ := weighted_strict g vv u p r b b₁
  refine ⟨t,t₁,?_⟩
  simp only [j]
  rw [electricMap.integral_comp_comm b₁,t₂,map_smul]

theorem weighted_local (l : SpatialLaunch Z q R G K Ω Y) (r : i = 0 ∨ i = 2)
    (z : Space) (n : 0 ≤ Y.scale z) (v : ∀ r > 0, 0 < f r)
    (m : Integrable (weightedKernel Z q Y i f z)) :
    ∃ t : ℝ, 0 < t ∧ (∫ y, weightedKernel Z q Y i f z y) =
      t • electricMap (Y.current z) := by
  by_cases h : Y.current z = 0
  · refine ⟨1,one_pos,?_⟩
    rcases r with rfl|rfl
    · simp [weightedKernel,rateKernel,dipole_D,Moments.deuteron,h]
    simp [weightedKernel,rateKernel,dipole_e,Moments.electron,h]
  obtain ⟨a,b⟩ := current_active l z h
  have p := lt_of_le_of_ne n (Ne.symm b)
  let k := (calibrated Z).moments (Y.scale z)
  have g : 0 < (Y.scale z)^5 * k.determinant := mul_pos (pow_pos p _)
    (add_pos (mul_pos k.ae k.rd) (mul_pos k.ad k.re))
  rcases r with rfl|rfl
  · exact weighted_transfer 0 z (calibrated Z).D _ _ (deuterium Z) v
      (div_pos (mul_pos (by norm_num) k.ae) g) p (masses_pos 0) h (kernel_D a z) m
  exact weighted_transfer 2 z (calibrated Z).E _ _ (electrons Z) v
    (div_pos (mul_pos (by norm_num) k.ad) g) p (masses_pos 2) h (kernel_e a z) m

theorem radial_forward (d : BalancedPulse b W S w Λ L F hi rate) (r : i = 0 ∨ i = 2)
    (k : ∀ r > 0, 0 < f r)
    (m : MemLp (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) 2 Species.ν) :
    Forward (current₀ d)
      (toCurrent (chargeUnit ε) b.Rₘ (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f)) := by
  filter_upwards [current_value d,radial_slice d.profile.data m] with z e h
  rw [e,h.2]
  have n : 0 ≤ (J.state w Λ (S (w/Λ))).scale z := by
    simp only [Gaps.state,Sources.data,cold]
    positivity
  exact weighted_local d.profile.data r z n k h.1

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
