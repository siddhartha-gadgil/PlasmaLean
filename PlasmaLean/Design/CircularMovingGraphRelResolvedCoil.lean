/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedEnclosure

/-! # Static winding work for the smoothed particle launch -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℝ} {pw : 0 < w} {pΛ : 0 < Λ} {f₀ : Total}
variable {Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Average.Spacetime → Space → ℝ} {J : ℝ → MaxwellGroup.State}

open Mollifier

theorem Run.coil_change (r : ∀ n, Run v pw pΛ e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) f₀ (k n) h (δ n))
    (a : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g)
    (run : GlobalDynamics (Sensors.radial _ d F hi) v.a.p P masses (charges e) rate S L (Λ*R+S) g
      f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) J)
    (pd : ∀ n, 0 < δ n)
    (init : ∀ᵐ y ∂ν, y.1 ∉ enclosure v w Λ → f₀ y = 0)
    (clear : cthickening S (enclosure v w Λ) ⊆ Dilation.back Λ ⁻¹' v.K)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    let B := coilState (incident_mem v pΛ)
    let X := forced (field v pw pΛ) (fun s => -J s) t
    ‖X+B‖^2 - ‖field v pw pΛ+B‖^2 = ‖X‖^2 - ‖field v pw pΛ‖^2 := by
  obtain ⟨src,el⟩ := a.global_current_support (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (P := fun _ => Q) (R₀ := Λ*R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x := fun _ => f₀) (Y := fun _ => field v pw pΛ)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) run.current pd (fun _ => init)
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  have c : ContDiff ℝ 1 (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  refine WaveZone.coil_work (compact_enclosure v w pΛ) (vac.isOpen.preimage c.continuous)
    (clear.trans (preimage_mono sub)) ?_ ?_ (coil_ae (incident_mem v pΛ)) ?_
    ((field_ae v pw pΛ).mono fun _ h => ⟨_,h⟩) src el run.timeInt.neg ht
  · exact (vac.contDiffOn.of_le (by norm_num)).comp c.contDiffOn (fun _ j => j)
  · intro y hy
    rw [scaled_curl,vac.curl_eq_zero _ hy,smul_zero]
  intro y l dis
  obtain ⟨u⟩ := traces v
  exact field_quiet u pw pΛ (fun _ hx he =>
    disjoint_left.mp dis (ball_subset_closedBall hx) (faces_subset he))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
