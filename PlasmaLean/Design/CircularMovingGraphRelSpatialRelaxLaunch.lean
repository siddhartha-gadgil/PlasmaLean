/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxRemainder
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCompared

/-! # Odd weights vanish at an unperturbed radial launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

theorem Window.odd (w : Window) (n : ℕ) (m : ℝ) (E p : Space) :
    w.component n m E (-p) = -w.component n m E p := by
  simp [component,weight,gate,q,V,Collision.H]

theorem empty_sample (i : Fin 6) (h : Space → ℝ) : sample i h 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p hp
  rw [hp,Pi.zero_apply,zero_mul]
  rfl

theorem inventory_sample {a₀ : Preparation} {c N : ℝ} (z : Zone a₀ c N)
    (i : Fin 6) (t : ℝ) (k : ∀ p, h (-p) = -h p) :
    sample i h ((inventory z).cell t) = 0 := by
  let F (p : Space) := (inventory z).profile i (t,p) * h p
  have e : sample i h ((inventory z).cell t) = ∫ p, F p := by
    apply integral_congr_ae
    filter_upwards [species_ae ((inventory z).cell_ae t) i] with p hp
    rw [hp]
    rfl
  have g : (fun p => F (-p)) = fun p => -F p := by
    ext p
    change (inventory z).profile i (t,-p) * h (-p) = -(_ * _)
    rw [(inventory z).radial i t _ _ (norm_neg _),k,mul_neg]
  rw [e]
  have v := congrArg (fun f : Space → ℝ => ∫ p, f p) g
  rw [integral_neg_eq_self,integral_neg] at v
  linarith

theorem launch_eq {v w : Cell} (h : Stability.Compared 0 v w) : w = v := by
  apply Lp.ext
  filter_upwards [h] with p hp
  simpa using hp

variable {τ b c ε : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)

theorem initial (i : Fin 6) (a : Space → ℝ) (k : ∀ p, h (-p) = -h p) :
    moment i a h r.cells 0 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Stability.compared (r:=r.run) (u:=r.cells) r.traces] with z hz
  rw [Pi.zero_apply]
  by_cases f : Dilation.back Λ z ∈ core d.v.R d.v.z
  · rw [launch_eq (hz.1 f),inventory_sample x _ _ k,mul_zero]
  by_cases g : Dilation.back Λ z ∈ core d.v.S d.v.w
  · rw [launch_eq (hz.2.1 f g),inventory_sample y _ _ k,mul_zero]
  rw [hz.2.2 g,empty_sample,mul_zero]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
