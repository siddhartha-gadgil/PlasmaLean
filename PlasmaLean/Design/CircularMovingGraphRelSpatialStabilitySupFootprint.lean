/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSignedPulse

/-! # Backward tubes of the doubled Maxwell regularizer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}


/-- The optical measurements from every earlier sphere involve only the
interior of the phase comparison region. Includes derivatives of the probe. -/
def Inside (b : Space) (J t : ℝ) (κ : Space → ℝ) :=
  ∀ s ∈ Icc 0 t, ∀ (w : Ray) (x : Space), x ∉ ball b (J-s) →
    κ =ᶠ[𝓝 (x-(t-s) • (w:Space))] (fun _ => 0)

theorem doubled_zero {ε : ℝ} (j : k.UnitAt ε) (y x : Space) (hx : 2*ε ≤ ‖x-y‖) :
    Retarded.doubled k y x = 0 := by
  rw [Retarded.doubled,Retarded.mix,convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change k.f z * k.f (x-z-y) = 0
  by_cases p : ε ≤ ‖z‖
  · rw [j.radius _ p,zero_mul]
  have a : ‖x-y‖ ≤ ‖x-z-y‖+‖z‖ := by
    nth_rw 1 [show x-y = (x-z-y)+z by abel]
    exact norm_add_le ..
  rw [j.radius _ (show ε ≤ ‖x-z-y‖ by linarith),mul_zero]

theorem inside_doubled {ε : ℝ} (j : k.UnitAt ε) {y : Space}
    (hy : y ∈ ball b (J-2*ε-t)) : Inside b J t (Retarded.doubled k y) := by
  intro s hs w x hx
  rw [mem_ball,dist_eq_norm] at hx hy
  have i : ‖x-b‖ ≤ ‖x-(t-s) • (w:Space)-y‖ + ‖(t-s) • (w:Space)‖ + ‖y-b‖ := by
    nth_rw 1 [show x-b = (x-(t-s) • (w:Space)-y)+(t-s) • (w:Space)+(y-b) by abel]
    exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),
    mem_sphere_zero_iff_norm.mp w.property,mul_one] at i
  have l : 2*ε < ‖x-(t-s) • (w:Space)-y‖ := by linarith
  filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds l))] with z hz
  exact doubled_zero j y z (le_of_lt hz)

theorem Inside.zero (i : Inside b J t κ) {s : ℝ} (hs : s ∈ Icc 0 t)
    (w : Ray) (x : Space) (hx : x ∉ ball b (J-s)) : κ (x-(t-s) • (w:Space)) = 0 :=
  (i s hs w x hx).eq_of_nhds

theorem Inside.light_zero (i : Inside b J t κ) {s : ℝ} (hs : s ∈ Icc 0 t)
    (w : Ray) (z : Phase) (hx : z.1 ∉ ball b (J-s)) :
    eval (light κ t w c F) s z = 0 := by
  simp [eval,Retarded.light,i.zero hs w z.1 hx,(i s hs w z.1 hx).fderiv_eq]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
