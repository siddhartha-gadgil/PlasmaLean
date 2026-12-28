/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLedger

/-! # Successful perturbed ten-second pulses with no exact ledger -/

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


open PhaseData Rel.Transfer Cuts Contract Burn.Operating

/-- At arbitrarily small positive perturbation radii one can attain
the ten-second gain and the prescribed yield accuracy while breaking
the equal-isotope inventory clause of every exact spatial ledger.
The same offset works at all sufficiently large scales. -/
theorem Robust.obstruction (rob : Robust x y v H e)
    (α : Fin 6 → ℝ) (pos : ∀ i, 0 ≤ α i)
    {η ε : ℝ} (pe : 0 < η) (eps : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) ε, ∃ (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors),
    ∀ᶠ Λ : ℝ in atTop, ∃ w u₀ w',
      Initialized v H x y e 1 P.A P₀ R Λ w u₀ ∧ Neutral (charges e) δ w w' ∧
      ∃ r : CompleteRun v H x y e 10 (by norm_num) P P₀ R N Q L s
          (fun i t => α i/t^3) Λ δ,
      (∀ n, (r.run n).w = w') ∧ (∃ f, Traced r f) ∧ ∀ f, Traced r f →
        (∀ t ∈ Icc (0:ℝ) 10, |released v Λ a.p P f t - target v x y t| < η) ∧
        Absorbed Λ f (released v Λ a.p P f 10) ∧ (∀ᵐ z, Split δ (f 0 z)) ∧
        ∀ {D : Set Space} (a' : SI.System D), Spatial.Thermal a' a.p P f →
        ∀ (cuts : ℝ → Set Space) (bulk : ℝ → ℝ → ℝ) (h : PulseHistory 10),
        Recorded cuts (Operation.input a' a.p P f).state.signals bulk h →
        ∀ (g : Geometry) {ρ : ℝ}, ρ ∈ Ioc (0:ℝ) 1 → ¬ Retain.SpatialLedger g ρ h := by
  obtain ⟨P,P₀,R,N,Q,_,_,_,_,_,_,_,_,d,r⟩ := rob
  obtain ⟨L,_,hL⟩ := (r α pos).exists
  let F := max L (Rel.Collision.A+7000)
  obtain ⟨_,_,_,_,_,_,g⟩ := hL F (le_max_left ..) (le_max_right ..)
  obtain ⟨σ,pσ,hσ⟩ := g η pe
  let δ := min σ ε
  have pd : 0 < δ := lt_min pσ.1 eps
  refine ⟨δ,⟨pd,min_le_right ..⟩,P,P₀,R,N,Q,L,Sensors.radial _ d F (le_max_right ..),?_⟩
  filter_upwards [hσ] with Λ hΛ
  obtain ⟨w,u₀,init,r⟩ := hΛ
  have old := initial_split init
  obtain ⟨z,neutral,biased⟩ := tilt e pd.le old init.1.1.neutral
  obtain ⟨u,l,_,t,b⟩ := r ⟨pd.le,min_le_left ..⟩ neutral
  refine ⟨w,u₀,z,init,neutral,u,l,t,?_⟩
  intro f tr
  obtain ⟨_,err,_,_,_,gain⟩ := b f tr
  have offset : ∀ᵐ x, Split δ (f 0 x) := by
    filter_upwards [Every.launch_eq tr,old,biased] with x hx hy hz
    rw [hx,l]
    exact hz.split hy
  exact ⟨err,gain,offset,fun _ th _ _ _ m g _ pr => ledger_obstruction pd th offset m g pr⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
