/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAllSweeps

/-! # Uniform momentum control in the outer plasma -/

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

set_option maxHeartbeats 600000 in
theorem mantle_control {C₀ : ℝ} (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (cfg : Settings s P P.A P₀ L c)
    (shared : Mild.Column.Shared x y P.A P₀) (pl : Q ≤ L)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate)
    (hn : 0 ≤ N) (e : ℝ) {g : ℝ} (pg : 0 < g) :
    ∃ σ > 0, ∀ᶠ Λ : ℝ in atTop, ∀ {R tol : ℝ} {b : Space} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {u : ℝ → Space → Cell}, Traced r u → 0 < Λ → tol ∈ Icc 0 σ →
      b ∈ scaledOuter v Λ → b ∉ scaledInner v Λ → b ∉ cthickening 13 (frontier (scaledInner v Λ)) →
      b ∉ cthickening 13 (frontier (scaledOuter v Λ)) →
      ∀ t ∈ Retain.I, ∀ᵐ z ∂volume.restrict (ball (SI.light • b) SI.light),
        gap v Λ x y u t z ≤ g := by
  have ref := cfg.ref shared.outer le_rfl
  have pp := shared.start.le
  have box : ∀ t ∈ Icc (0:ℝ) 10, Box (P.A+10*N) ((inventory y).cell t) := by
    intro t ht
    filter_upwards [(inventory y).cell_ae t] with z d
    rw [d]
    exact Icc_subset_Icc_right (le_add_of_nonneg_right (mul_nonneg (by norm_num) hn))
      (shared.outer.density t ht z)
  obtain ⟨Z,pz,j⟩ := Supremum.strong (c:=c) ch bd wall pl sg h N e
    (by positivity) ref box
  let K := Species.μ.real (allSlots L)*Z*P.A
  have pk : 0 ≤ K := by unfold K; positivity
  refine ⟨g/(K+1),by positivity,?_⟩
  filter_upwards [j] with Λ j R tol b pt r u tr p ht o i d w t h
  have so : ball b 12 ⊆ scaledOuter v Λ := fun z m => (CompleteRun.same_side w _ m).mpr o
  have di : Disjoint (ball b 12) (scaledInner v Λ) :=
    disjoint_left.mpr fun z hz j => i ((CompleteRun.same_side d z hz).mp j)
  have shield : closedBall b (12+1) ⊆ Dilation.back Λ ⁻¹' away v := by
    norm_num
    exact CompleteRun.shield wall p d w
  have l := j r ht.1 (by norm_num : (1:ℝ)+10 < 12)
    (middle_start (x:=x) (inventory y) di so) shield u tr t h
  have m : Species.μ.real (allSlots L)*(Z*(tol*P.A)) ≤ g := by
    have k := (le_div_iff₀ (by positivity : 0 < K+1)).mp ht.2
    unfold K at k
    linarith only [k,ht.1]
  have a : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  rw [physical_ball,Dilation.back,inv_smul_smul₀ Spatial.light_pos.ne']
  filter_upwards [ae_restrict_of_ae (a.ae ((ae_restrict_iff' measurableSet_ball).mp l)),
    ae_restrict_mem (measurableSet_ball.preimage
      (show Measurable (Dilation.back SI.light) by unfold Dilation.back; fun_prop))] with z hz hy
  change Dilation.back SI.light z ∈ ball b 1 at hy
  have m₀ : Dilation.back SI.light z ∈ ball b 12 := ball_subset_ball (by norm_num : (1:ℝ) ≤ 12) hy
  have ni : z ∉ scaledInner v (SI.light*Λ) := by
    unfold scaledInner
    rw [← CompleteRun.scale_preimage]
    exact disjoint_left.mp di m₀
  have k : z ∈ scaledOuter v (SI.light*Λ) := by
    unfold scaledOuter
    rw [← CompleteRun.scale_preimage]
    exact so m₀
  rw [(gap_values z).2.1 ni k]
  exact (hz hy).2.trans m

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
