/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDensityLaw

/-! # Every nearby depleted homogeneous launch is an admissible patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


variable {ρ : ℝ} {w w' : Total} {u₀ : MaxwellGroup.State}

theorem density_allowed (z : Rel.Kernel.Zone a c ρ) (h : Column.Shared x y M P₀)
    (l : P₀ ≤ L) (N : ℝ) :
    (inventory z).cell 0 ∈ Invariance.Allowed M N L 0 := by
  have p : 0 ≤ ρ := density_nonneg z
  have k : ∀ᵐ u ∂Species.μ, (inventory z).cell 0 u = ρ * (inventory x).cell 0 u := by
    filter_upwards [Invariance.proportional x z,Invariance.proportional x x] with u j m
    rw [m,j,one_mul]
  have b : Box M ((inventory z).cell 0) := by
    filter_upwards [k,(inventory x).cell_ae 0] with u j m
    rw [j,m]
    have v := h.inner.density 0 (by simp) u
    exact ⟨mul_nonneg p v.1,(mul_le_of_le_one_left v.1 z.density.2).trans v.2⟩
  refine ⟨by simpa using b,Filter.Eventually.mono b (fun _ j _ => j),?_⟩
  filter_upwards [k,(inventory x).cell_ae 0] with u j m d
  rw [j,m,h.inner.support 0 (by simp) u (fun i => d (closedBall_subset_closedBall l i)),mul_zero]

/-- This criterion checks only a common multiplier of the original
launch on one ball. All the operating caps are unchanged. -/
theorem plateau_of_density (hρ : ρ ∈ Icc (0.9:ℝ) 1)
    (init : Initialized v H x y e 1 P.A P₀ R Λ w u₀)
    (h : Column.Shared x y P.A P₀) (q : P₀ ≤ Q) (cfg : Settings s P P.A Q L c)
    (ceiling : P.A+10*N ≤ s.v.M)
    (src : Mild.Source (charges e) 10 (P.loss+Sensors.shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)))
    (inside : b ∈ scaledInner v Λ) (d : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    (patch : ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = ρ*w z) :
    Plateau a s P L w' b := by
  obtain ⟨z⟩ := a.zone x.fit hρ
  have ok := density_allowed z h (q.trans cfg.hl) N
  have ref := Invariance.radial_reference _ src cfg ceiling ok
  obtain ⟨C,_,k⟩ := (inventory z).cover
  have p : 0 ≤ C := le_trans (k.density 0 (by simp) (0,0)).1
    (k.density 0 (by simp) (0,0)).2
  refine ⟨_,_,C,ref,(inventory z).continuous,p,k.density,?_⟩
  filter_upwards [patch,init.2.1,
    Measure.quasiMeasurePreserving_snd.ae (Invariance.proportional x z),
    Measure.quasiMeasurePreserving_snd.ae ((inventory z).cell_ae 0)] with u j k i w h
  exact (j h).trans ((congrArg (ρ * ·) (k.1 ((CompleteRun.same_side d _ h).mpr inside))).trans
    (i.symm.trans w))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
