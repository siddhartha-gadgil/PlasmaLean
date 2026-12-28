/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityStrict

/-! # Actual preassigned pulses outside the growing protected class -/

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


/-- At every sufficiently large scale, the SAME survey works for
a full interval of positive amplitudes changing almost all the old
protected region away from a single fixed-radius launching ball. -/
theorem Preassigned.escape {ha : a.Sharp} (h : Preassigned x y v H W ε ha)
    (inner : (core v.R v.z).Nonempty) (α : Fin 6 → ℝ) (pos : ∀ i, 0 ≤ α i)
    {η : ℝ} (p : 0 < η) :
    let e := Spatial.chargeUnit ε
    ∃ (B : Set Space) (d D : ℝ) (P : Parameters) (P₀ R N Q L F : ℝ) (s : Sensors),
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      (∃ q : Survey v W B d D Λ, q.Sweeps) ∧
      ∃ w u₀, Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧
      ∀ q : Survey v W B d D Λ, q.Sweeps →
      ∃ (q' : Survey v W B d D Λ) (b : Space), Planned q q' b ∧
      ∀ δ ∈ Ioc (0:ℝ) σ, ∃ w' : Total,
        Neutral (charges e) δ w w' ∧ (∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = w z) ∧
        ∃ u : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s
            (fun i s => α i/s^3) Λ δ,
          (∀ n, (u.run n).w = w') ∧ ¬ Guard q (resolutionCut Λ) u ∧
          (∃ f, Traced u f) ∧ ∀ f, Traced u f →
            (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
            Absorbed Λ f (released v Λ a.p P f 10) ∧
            ∃ σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W), Instrumented u W f σ F ∧
            ∀ p : Burn.Operating.Plant, p.Safe →
            ∃ l, Logged q' σ a.p P f ε δ p l ∧ Successful q' x y ha l := by
  obtain ⟨B,_,ba,d,D,_,_,P,P₀,R,N,Q,_,_,_,_,_,_,_,_,hP,z⟩ := h
  obtain ⟨L,_,hL⟩ := (z α pos).exists
  let F := max L (Rel.Collision.A+7000)
  obtain ⟨_,_,_,F₀,_,_,_,k⟩ := hL F (le_max_left ..) (le_max_right ..)
  obtain ⟨σ,j,w⟩ := k η p
  refine ⟨B,d,D,P,P₀,R,N,Q,L,F₀,Sensors.radial _ hP F (le_max_right ..),σ,j,?_⟩
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  filter_upwards [w (SI.light^3*volume.real (ball (0:Space) 12)),fits_resolution inner,
    scale.eventually (eventually_ge_atTop 1)] with Λ l fit pl
  obtain ⟨sw,w,u₀,init,t⟩ := l
  refine ⟨sw,w,u₀,init,?_⟩
  intro q hq
  obtain ⟨size,q',b,plan,r⟩ := t q hq
  refine ⟨q',b,plan,?_⟩
  intro δ hd
  obtain ⟨w',n,a,u⟩ := beyond_guard init
    ((q.buffer pl fit).trans (preimage_mono (subset_closure.trans ba))) size hd.1 b
  obtain ⟨g,v,z,_,i,k⟩ := r (Ioc_subset_Icc_self hd) n
  refine ⟨w',n,a,v,z,u v z,i,?_⟩
  intro f tr
  obtain ⟨_,e,_,_,_,gain,σ,j,k⟩ := k f tr
  refine ⟨e,gain,σ,j,?_⟩
  intro p safe
  obtain ⟨l,b,w⟩ := k p safe
  exact ⟨l,b,w (g a)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
