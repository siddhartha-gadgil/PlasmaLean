/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialVariation

/-! # Stability inequalities for every physical fixed-wall displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial Stress Forms GraphMetric.Dilation Vacuum Newton Frequency WallVacuum
open CoilControl.SmoothBoundary Fields.QSRank CurvedFace
open scoped RealInnerProductSpace
namespace Amplitude


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
  {W U V D : Set Space} {b p q C L d : ℝ}
  {f g : Label} {X Y : Space → Space}


/-- The SI wall response and stability inequalities hold for every compatible
motion at every positive scale, with the height penalty also converted. -/
theorem wall (u : WallData v H pulsePermeability p q b i o U V D W Ψ C)
    (he : 0 < ε) (pl : 0 < L) (m : ScaledMotion L i o Ψ f g X Y) :
    (∃! T, response v H W L ε g T) ∧
    ∀ T, response v H W L ε g T → ∀ γ : ℝ, 0 ≤ γ →
      let Q := quadratic v H i o Ψ W L ε f g X Y T γ p q
      let E := magnetic v W L (magneticUnit ε) X Y T
      let P := scaledCompression v L X Y γ p q
      0 ≤ Q ∧ (permeability ε)⁻¹ *
        (E/2 + magneticUnit ε^2 * (heightMass L i f + heightMass L o g)/L) + P ≤ Q ∧
      i.loadHalf f + o.loadHalf g ≤ C / magneticUnit ε^2 / L * (2 * permeability ε * Q) ∧
      (Q = 0 → f = 0 ∧ g = 0 ∧ E = 0 ∧ P = 0) := by
  obtain ⟨⟨T,rt,un⟩,k⟩ := wall_scaled u pl m
  have hd := magnetic_positive he
  refine ⟨⟨magneticUnit ε • T,least rt hd,fun _ z => unique he un z⟩,?_⟩
  intro Z z γ pg
  rw [unique he un z]
  dsimp only
  rw [quadratic_eq he,magnetic_scale,← magnetic_match he]
  obtain ⟨pos,low,hf,zero⟩ := k T rt γ pg
  have m1 (E H : ℝ) :
      (magneticUnit ε ^ 2 * pulsePermeability)⁻¹ *
        (magneticUnit ε ^ 2 * E / 2 + magneticUnit ε ^ 2 * H / L) =
      pulsePermeability⁻¹ * (E / 2 + H / L) := by
    rw [mul_div_assoc,mul_div_assoc,← mul_add,mul_inv,← mul_assoc,
      mul_right_comm _ pulsePermeability⁻¹,inv_mul_cancel₀ (by positivity),one_mul]
  have m2 (Q : ℝ) : C / magneticUnit ε^2 / L * (2 * (magneticUnit ε^2 * pulsePermeability) * Q) =
      C/L * (2 * pulsePermeability * Q) := by
    field_simp
  rw [m1,m2]
  refine ⟨pos,low,hf,fun h => ?_⟩
  obtain ⟨a,b,c,d⟩ := zero h
  exact ⟨a,b,by rw [c,mul_zero],d⟩

end Amplitude

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
