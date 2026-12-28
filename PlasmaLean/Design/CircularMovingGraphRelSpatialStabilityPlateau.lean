/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCentered

/-! # Admissible homogeneous launch patches from radial cell problems -/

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


variable {w w' : Total}

/-- A launch-only condition. The auxiliary problem is a radial
cell ODE, with the same controller and no spatial field to solve for.
The common value at time zero need not equal the nominal launch. -/
def Plateau (a : Rel.Kernel.Preparation) (s : Sensors) (P : Parameters)
    (L : ℝ) (w : Total) (b : Space) : Prop :=
  ∃ Y V M, ReferenceCell a s P 10 L Y V ∧ Continuous V ∧ 0 ≤ M ∧
    (∀ t ∈ Icc 0 10, ∀ z, value Y t z ∈ Icc 0 M) ∧
    ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w z = value Y 0 z.2

theorem plateau_of_fixed {u₀ : MaxwellGroup.State}
    (init : Initialized v H x y e 1 M P₀ R Λ w u₀)
    (s₀ : Settings s P M P' L c) (h : Column.Shared x y M P')
    (inside : b ∈ scaledInner v Λ) (d : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    (fixed : ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → w' z = w z) :
    Plateau a s P L w' b := by
  have si : ball b 12 ⊆ scaledInner v Λ := fun w hw => (CompleteRun.same_side d w hw).mpr inside
  refine ⟨_,_,M,s₀.ref h.inner le_rfl,(inventory x).continuous,h.start.le,h.inner.density,?_⟩
  filter_upwards [fixed,init.2.1] with z u j hz
  rw [u hz,j.1 (si hz)]
  simpa only [particles,ite_eq_left (si hz),one_mul] using
    inner_start (y:=y) (O:=scaledOuter v Λ) (inventory x) si z hz

theorem Plateau.flat (j : Plateau a s P L w' b) (l : ∀ n, (r.run n).w = w')
    (g : Traced r u) (ch : Continuous H) (sg : Sample.Singular L rate)
    (pm : 0 ≤ P.A+10*N)
    (clear : closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v) :
    Flat u b := by
  obtain ⟨Y,V',M,ref,cv,m,bd,hit⟩ := j
  have h₀ (n : ℕ) : phaseDistance 0 b 12 (r.run n).w Y 0 = 0 := by
    rw [phaseDistance_eq,zero_add,l]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hit,
      ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z a f
    simp [a f.1]
  have a : ∀ᶠ n in atTop, closedBall (0+b) (12+r.ε n) ⊆ Dilation.back Λ ⁻¹' away v := by
    rw [zero_add]
    exact Eventually.of_forall fun n => (closedBall_subset_closedBall
      (show 12+r.ε n ≤ 13 by linarith [r.le n])).trans clear
  have init : Tendsto (fun n => phaseDistance 0 b 12 (r.run n).w Y 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (h₀ n).symm
  obtain ⟨Z,lim,close⟩ := StoppedRun.exterior_cone (amp:=fun _ => tol) (Λ:=fun _ => Λ) (b:=fun _ => 0)
    (J:=12) (d:=1) r.run ref (by norm_num) le_rfl (r.full.mono fun _ h => h.ge)
    (by norm_num) zero_le_one r.unit r.pos r.thin r.pos a init
  have h : Continuous (H ∘ Dilation.back Λ) := ch.comp (by unfold Dilation.back; fun_prop)
  intro t ht
  refine ⟨V' t,?_⟩
  exact Every.local_eq g r.whole pm h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    r.meas sg b cv (r.patch_cells g ref m bd lim (close.mono fun _ hi t ht => (hi t ht).1)) t ht

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
